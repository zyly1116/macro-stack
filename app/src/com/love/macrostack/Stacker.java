package com.love.macrostack;

import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Matrix;
import android.media.ExifInterface;

import java.io.BufferedOutputStream;
import java.io.ByteArrayOutputStream;
import java.io.File;
import java.io.FileOutputStream;
import java.io.IOException;
import java.io.OutputStream;
import java.nio.charset.StandardCharsets;
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Date;
import java.util.List;
import java.util.Locale;
import java.util.zip.CRC32;
import java.util.zip.Deflater;

/**
 * Focus-stacking merge engine v5.
 *
 * Quality path: per-channel exposure/colour-drift compensation, linear-light
 * blending, coarse-to-fine alignment (translation + focus-breathing scale +
 * small rotation), Sobel+Laplacian multi-scale focus measure with an
 * adaptive noise floor, tight weight curve for low halos, two-band detail
 * enhancement, half-resolution chroma denoising, vibrance and soft highlight
 * rolloff.
 *
 * Output path: streamed row-by-row writers, so giant files do not need a
 * giant Bitmap. PNG is written by a streaming encoder, TIFF is 16-bit
 * uncompressed RGB (6 bytes/pixel: 50MP is about 300MB), and an optional
 * 2x upscale is bilinear-interpolated while streaming. Upscaling enlarges
 * the file and dimensions; it does not create new detail.
 *
 * The engine never silently downscales: if memory runs out it fails with an
 * honest message and the caller decides what to change.
 */
public final class Stacker {

    public static final int FORMAT_PNG = 0;
    public static final int FORMAT_JPEG = 1;
    public static final int FORMAT_TIFF16 = 2;

    public interface Progress {
        void onProgress(String message, int percent);

        /** Live sharp-region heatmap: color shows which frame is sharpest
         *  at each spot, building up as frames are merged. */
        default void onHeatmap(Bitmap heatmap, int stacked, int total) {
        }

        default boolean isCancelled() {
            return false;
        }
    }

    public static final class Options {
        public int maxLongEdge = 8192;
        public int format = FORMAT_PNG;
        public boolean upscale2x = false;
        /** Fine-detail (unsharp) strength, roughly 0.3 weak .. 1.0 strong. */
        public float sharpen = 0.7f;
        public boolean linearBlend = true;
        public boolean vibrance = true;
        public String description = "";

        public Options() {
        }

        public Options(int maxLongEdge, boolean png) {
            this.maxLongEdge = maxLongEdge;
            this.format = png ? FORMAT_PNG : FORMAT_JPEG;
        }
    }

    public static final class Result {
        public final int width;
        public final int height;
        public final long fileBytes;
        public final int framesUsed;
        public final int framesDropped;
        public final int sharpCoverage; // percent of pixels with a sharp source
        public final String heatmapName;
        public final String depthName;
        public final int uselessFrames; // frames winning <0.05% of pixels
        public final int edgeCoverage; // % of pixels won by first+last frame
        public final int format;
        public final boolean upscale2x;
        public final int sourceWidth;
        public final int sourceHeight;
        public final float alignMeanPx;
        public final long mergeMillis;
        /** Viewable companion copy (TIFF16 only): same dimensions,
         *  JPEG q97 (PNG fallback), so phone galleries can show it. */
        public final String viewName;
        public final long viewBytes;

        Result(int width, int height, long fileBytes, int framesUsed,
               int framesDropped, int sharpCoverage, String heatmapName,
               String depthName, int uselessFrames, int edgeCoverage,
               int format, boolean upscale2x, int sourceWidth, int sourceHeight,
               float alignMeanPx, long mergeMillis,
               String viewName, long viewBytes) {
            this.width = width;
            this.height = height;
            this.fileBytes = fileBytes;
            this.framesUsed = framesUsed;
            this.framesDropped = framesDropped;
            this.sharpCoverage = sharpCoverage;
            this.heatmapName = heatmapName;
            this.depthName = depthName;
            this.uselessFrames = uselessFrames;
            this.edgeCoverage = edgeCoverage;
            this.format = format;
            this.upscale2x = upscale2x;
            this.sourceWidth = sourceWidth;
            this.sourceHeight = sourceHeight;
            this.alignMeanPx = alignMeanPx;
            this.mergeMillis = mergeMillis;
            this.viewName = viewName != null ? viewName : "";
            this.viewBytes = viewBytes;
        }
    }

    private Stacker() {}

    /** Rough output file size for storage pre-checks. PNG/JPEG vary with
     *  content; TIFF16 is exact apart from a few hundred header bytes. */
    public static long estimateOutputBytes(int width, int height, Options opt) {
        long px = (long) width * height * (opt.upscale2x ? 4L : 1L);
        switch (opt.format) {
            case FORMAT_TIFF16:
                // TIFF16 giant + same-size viewable JPEG companion.
                return px * 6L + px * 3L / 4L + 4096L;
            case FORMAT_JPEG:
                return px * 3L / 4L;
            default:
                return px * 2L;
        }
    }

    /** Backwards-compatible entry. No silent downscale fallback any more:
     *  an OOM is reported honestly so the user can choose a smaller output
     *  edge or fewer frames instead of getting a quietly smaller photo. */
    public static Result mergeWithFallback(List<File> frames, File outFile,
                                           int maxLongEdge, boolean png,
                                           Progress progress) throws Exception {
        try {
            return merge(frames, outFile, new Options(maxLongEdge, png), progress);
        } catch (OutOfMemoryError oom) {
            System.gc();
            throw new Exception("内存不足，合成已停止（没有偷偷缩小图片）。"
                    + "请在设置里把输出长边调小一档，或减少拍摄张数后重试");
        }
    }

    public static Result merge(List<File> frames, File outFile, Options opt,
                               Progress progress) throws Exception {
        long mergeStart = System.currentTimeMillis();
        if (frames.size() < 2) throw new IllegalArgumentException("至少需要 2 张照片才能堆栈");
        if (frames.size() > 240) throw new IllegalArgumentException(
                "一次最多合成 240 张，请分批导入");
        // Bad-frame rejection + per-channel gain compensation: frames whose
        // mean brightness jumps far from the median (black frame, flash
        // misfire, exposure jump) would poison the blend; small brightness
        // and colour drift between frames causes banding and colour steps.
        int dropped = 0;
        float[][] frameGain; // [frame][r,g,b]
        {
            float[][] means = new float[frames.size()][3];
            float[] sharpScore = new float[frames.size()];
            for (int i = 0; i < frames.size(); i++) {
                Bitmap t = decodeScaled(frames.get(i), 160, 120);
                int[] tp = new int[160 * 120];
                t.getPixels(tp, 0, 160, 0, 0, 160, 120);
                t.recycle();
                long sumR = 0, sumG = 0, sumB = 0;
                for (int c : tp) {
                    sumR += (c >> 16) & 0xFF;
                    sumG += (c >> 8) & 0xFF;
                    sumB += c & 0xFF;
                }
                means[i][0] = sumR / (float) tp.length;
                means[i][1] = sumG / (float) tp.length;
                means[i][2] = sumB / (float) tp.length;
                // Sharpness score: 95th-percentile gradient. Every bracket
                // frame has some plane in focus, so a shaken/blurred frame
                // stands out with a far lower score.
                int[] grads = new int[(160 - 2) * (120 - 2)];
                int gi = 0;
                for (int y = 1; y < 119; y++) {
                    int base = y * 160;
                    for (int x = 1; x < 159; x++) {
                        int gx = luminance(tp[base + x + 1]) - luminance(tp[base + x - 1]);
                        int gy = luminance(tp[base + 160 + x]) - luminance(tp[base - 160 + x]);
                        grads[gi++] = Math.abs(gx) + Math.abs(gy);
                    }
                }
                java.util.Arrays.sort(grads);
                sharpScore[i] = grads[(int) (grads.length * 0.95f)];
            }
            float[] medianCh = new float[3];
            for (int ch = 0; ch < 3; ch++) {
                float[] sorted = new float[frames.size()];
                for (int i = 0; i < frames.size(); i++) sorted[i] = means[i][ch];
                java.util.Arrays.sort(sorted);
                medianCh[ch] = sorted[sorted.length / 2];
            }
            float median = (medianCh[0] * 299f + medianCh[1] * 587f
                    + medianCh[2] * 114f) / 1000f;
            float[] sortedSharp = sharpScore.clone();
            java.util.Arrays.sort(sortedSharp);
            float medianSharp = sortedSharp[sortedSharp.length / 2];
            int droppedExposure = 0, droppedBlur = 0;
            List<File> kept = new ArrayList<>();
            List<float[]> gains = new ArrayList<>();
            for (int i = 0; i < frames.size(); i++) {
                float mean = (means[i][0] * 299f + means[i][1] * 587f
                        + means[i][2] * 114f) / 1000f;
                boolean badExposure = median > 4f
                        && (mean < median * 0.5f || mean > median * 1.9f);
                // Interior frames only: first/last define the focus range,
                // and neighbours cover an interior frame's plane.
                boolean badBlur = i > 0 && i < frames.size() - 1
                        && medianSharp > 12f && sharpScore[i] < medianSharp * 0.38f;
                boolean bad = badExposure || badBlur;
                if (bad && frames.size() - dropped > 3) {
                    dropped++;
                    if (badBlur && !badExposure) droppedBlur++; else droppedExposure++;
                } else {
                    kept.add(frames.get(i));
                    float[] g = new float[3];
                    for (int ch = 0; ch < 3; ch++) {
                        float ratio = means[i][ch] > 4f ? medianCh[ch] / means[i][ch] : 1f;
                        g[ch] = Math.max(0.85f, Math.min(1.18f, ratio));
                    }
                    gains.add(g);
                }
            }
            if (dropped > 0) {
                progress.onProgress("已自动剔除 " + dropped + " 张异常帧（曝光 "
                        + droppedExposure + " · 模糊/晃动 " + droppedBlur + "）", 2);
                frames = kept;
            }
            frameGain = gains.toArray(new float[0][]);
        }

        int[] firstDims = orientedDims(frames.get(0));
        // Mixed-size imports: warn instead of silently stretching quietly.
        for (int i = 1; i < frames.size(); i++) {
            int[] d = orientedDims(frames.get(i));
            if (Math.abs(d[0] - firstDims[0]) > firstDims[0] / 50
                    || Math.abs(d[1] - firstDims[1]) > firstDims[1] / 50) {
                progress.onProgress("提醒：照片尺寸不完全一致（首张 "
                        + firstDims[0] + "×" + firstDims[1] + "，第 " + (i + 1)
                        + " 张 " + d[0] + "×" + d[1] + "），将按首张尺寸对齐", 2);
                break;
            }
        }
        float scale = Math.min(1f, (float) opt.maxLongEdge
                / Math.max(firstDims[0], firstDims[1]));
        int workW = Math.max(64, Math.round(firstDims[0] * scale));
        int workH = Math.max(64, Math.round(firstDims[1] * scale));

        // Memory pre-check: warn early with real numbers, still try.
        long estBytes = (long) workW * workH * 34L;
        long heap = Runtime.getRuntime().maxMemory();
        if (estBytes > heap * 0.85) {
            progress.onProgress("提醒：原尺寸合成预计需要约 "
                    + (estBytes / 1048576L) + "MB 内存（可用约 "
                    + (heap / 1048576L) + "MB），若失败请调小输出长边", 2);
        }

        progress.onProgress("正在对齐 " + frames.size() + " 张照片…", 3);
        Alignment[] alignments = computeAlignments(frames, workW, workH, progress);
        float alignSum = 0f;
        int marginX = 12, marginY = 12;
        for (Alignment a : alignments) {
            alignSum += (Math.abs(a.dx) + Math.abs(a.dy)) / 2f;
            marginX = Math.max(marginX, Math.round(Math.abs(a.dx)) + 8);
            marginY = Math.max(marginY, Math.round(Math.abs(a.dy)) + 8);
        }
        float alignMeanPx = frames.isEmpty() ? 0f : alignSum / frames.size();
        // Small allowance for focus-breathing scale/rotation at the edges;
        // keep the crop minimal so output stays close to capture size.
        marginX = Math.min(marginX + workW / 100, workW / 10);
        marginY = Math.min(marginY + workH / 100, workH / 10);
        int outW = workW - 2 * marginX;
        int outH = workH - 2 * marginY;
        int outPixels = outW * outH;
        float cx = workW / 2f;
        float cy = workH / 2f;

        float[] accR = new float[outPixels];
        float[] accG = new float[outPixels];
        float[] accB = new float[outPixels];
        float[] denom = new float[outPixels];
        byte[] bestIdx = new byte[outPixels];
        short[] bestFocus = new short[outPixels];
        float[] weightLut = buildWeightLut();
        float[] srgbToLinear = buildSrgbToLinear();
        int blurRadius = Math.max(3, Math.min(8, Math.max(workW, workH) / 700));

        int[] pixels = new int[workW * workH];
        float[] focus = new float[workW * workH];
        float[] blurred = new float[workW * workH];
        float[] tmp = new float[workW * workH];

        for (int i = 0; i < frames.size(); i++) {
            if (progress.isCancelled()) throw new Exception("已取消合成");
            progress.onProgress("合成中 " + (i + 1) + "/" + frames.size(),
                    8 + (int) (80f * i / frames.size()));
            Bitmap bmp = decodeScaled(frames.get(i), workW, workH);
            bmp.getPixels(pixels, 0, workW, 0, 0, workW, workH);
            bmp.recycle();
            focusMeasure(pixels, workW, workH, focus);
            // Multi-scale focus measure: tight fine scale for clean
            // transitions (less halo) + coarse scale so smooth-but-sharp
            // regions are not mistaken for blur.
            boxBlur(focus, tmp, blurred, workW, workH, Math.max(2, blurRadius / 2));
            boxBlur(focus, tmp, focus, workW, workH, blurRadius * 3);
            for (int k = 0; k < blurred.length; k++) {
                blurred[k] = blurred[k] * 0.65f + focus[k] * 0.35f;
            }

            Alignment a = alignments[i];
            float[] gain = frameGain[i];
            final int frameIdx = i;
            final int marginXF = marginX, marginYF = marginY;
            final int[] pxF = pixels;
            final float[] blurF = blurred;
            final float[] accRF = accR, accGF = accG, accBF = accB, denomF = denom;
            final byte[] bestIdxF = bestIdx;
            final short[] bestFocusF = bestFocus;
            final boolean linear = opt.linearBlend;
            final float cosA = (float) Math.cos(a.angle);
            final float sinA = (float) Math.sin(a.angle);
            int threads = Math.max(1, Math.min(6,
                    Runtime.getRuntime().availableProcessors()));
            Thread[] workers = new Thread[threads];
            for (int t = 0; t < threads; t++) {
                final int yStart = outH * t / threads;
                final int yEnd = outH * (t + 1) / threads;
                workers[t] = new Thread(() -> {
                    for (int y = yStart; y < yEnd; y++) {
                        float dyC = (y + marginYF - cy) * a.scale;
                        int outBase = y * outW;
                        for (int x = 0; x < outW; x++) {
                            float dxC = (x + marginXF - cx) * a.scale;
                            float srcXf = cx + dxC * cosA - dyC * sinA + a.dx;
                            float srcYf = cy + dxC * sinA + dyC * cosA + a.dy;
                            int x0 = clamp((int) Math.floor(srcXf), 0, workW - 2);
                            int y0 = clamp((int) Math.floor(srcYf), 0, workH - 2);
                            float fx = clamp01(srcXf - x0);
                            float fy = clamp01(srcYf - y0);
                            int row0 = y0 * workW;
                            int row1 = row0 + workW;
                            float b = bilinear(blurF, row0, row1, x0, fx, fy);
                            float bb = b > 3f ? b - 3f : 0f; // soft threshold
                            int lutIdx = (int) (bb * 2f);
                            if (lutIdx > 511) lutIdx = 511;
                            float w = weightLut[lutIdx] + 0.003f;
                            int idx = outBase + x;
                            float r = bilinearChannel(pxF, row0, row1, x0, fx, fy, 16);
                            float g = bilinearChannel(pxF, row0, row1, x0, fx, fy, 8);
                            float bl = bilinearChannel(pxF, row0, row1, x0, fx, fy, 0);
                            if (linear) {
                                r = toLinear(srgbToLinear, r);
                                g = toLinear(srgbToLinear, g);
                                bl = toLinear(srgbToLinear, bl);
                            }
                            accRF[idx] += r * w * gain[0];
                            accGF[idx] += g * w * gain[1];
                            accBF[idx] += bl * w * gain[2];
                            denomF[idx] += w;
                            short bs = (short) Math.min(32767, (int) (b * 16f));
                            if (bs > bestFocusF[idx]) {
                                bestFocusF[idx] = bs;
                                bestIdxF[idx] = (byte) frameIdx;
                            }
                        }
                    }
                }, "stack-merge-" + t);
                workers[t].start();
            }
            for (Thread worker : workers) worker.join();
            progress.onHeatmap(buildHeatmap(bestIdx, outW, outH, frames.size()),
                    i + 1, frames.size());
        }

        int sharpHit = 0, sharpTotal = 0;
        for (int i = 0; i < outPixels; i += 4) {
            sharpTotal++;
            if (bestFocus[i] > 16 * 16) sharpHit++;
        }
        int sharpCoverage = sharpTotal > 0 ? sharpHit * 100 / sharpTotal : 0;
        long[] winCount = new long[frames.size()];
        for (int i = 0; i < outPixels; i += 2) {
            winCount[bestIdx[i] & 0xFF]++;
        }
        long winTotal = 0;
        for (long c : winCount) winTotal += c;
        int uselessFrames = 0;
        for (long c : winCount) {
            if (winTotal > 0 && c * 2000 < winTotal) uselessFrames++; // <0.05%
        }
        int edgeCoverage = winTotal > 0 && frames.size() > 1
                ? (int) ((winCount[0] + winCount[frames.size() - 1]) * 100 / winTotal) : 0;
        String heatmapName = "";
        String depthName = "";
        try {
            String base = outFile.getName().replaceFirst("\\.[^.]+$", "");
            File heatFile = new File(outFile.getParentFile(), base + "_heatmap.png");
            Bitmap heat = buildHeatmap(bestIdx, outW, outH, frames.size(), 720);
            try (FileOutputStream hfos = new FileOutputStream(heatFile)) {
                heat.compress(Bitmap.CompressFormat.PNG, 100, hfos);
            }
            heat.recycle();
            heatmapName = heatFile.getName();
            File depthFile = new File(outFile.getParentFile(), base + "_depth.png");
            Bitmap depth = buildDepthMap(bestIdx, outW, outH, frames.size(), 720);
            try (FileOutputStream dfos = new FileOutputStream(depthFile)) {
                depth.compress(Bitmap.CompressFormat.PNG, 100, dfos);
            }
            depth.recycle();
            depthName = depthFile.getName();
        } catch (Exception ignored) {
        }
        bestIdx = null;
        bestFocus = null;
        pixels = null;
        focus = null;
        blurred = null;
        tmp = null;
        System.gc();

        // Final-image preparation in display (sRGB) space.
        float[] linearToSrgb = buildLinearToSrgb();
        float[] lum = new float[outPixels];
        for (int i = 0; i < outPixels; i++) {
            float d = denom[i] > 0 ? denom[i] : 1f;
            float r = accR[i] / d, g = accG[i] / d, b = accB[i] / d;
            if (opt.linearBlend) {
                r = toSrgb(linearToSrgb, r);
                g = toSrgb(linearToSrgb, g);
                b = toSrgb(linearToSrgb, b);
            }
            lum[i] = (r * 299f + g * 587f + b * 114f) / 1000f;
        }
        // Two-band detail: fine unsharp (radius 2) + local contrast
        // (radius 12, small amount) for micro-texture without halos.
        float[] lumFine = new float[outPixels];
        float[] lumCoarse = new float[outPixels];
        float[] lumTmp = new float[outPixels];
        boxBlur(lum, lumTmp, lumFine, outW, outH, 2);
        boxBlur(lum, lumTmp, lumCoarse, outW, outH, 12);
        lumTmp = null;

        // Half-resolution chroma denoise: colour noise is blurred away
        // while luminance detail stays untouched.
        int halfW = Math.max(2, outW / 2);
        int halfH = Math.max(2, outH / 2);
        float[] cbHalf = new float[halfW * halfH];
        float[] crHalf = new float[halfW * halfH];
        for (int y = 0; y < halfH; y++) {
            for (int x = 0; x < halfW; x++) {
                int idx = (y * 2) * outW + x * 2;
                float d = denom[idx] > 0 ? denom[idx] : 1f;
                float r = accR[idx] / d, b = accB[idx] / d;
                if (opt.linearBlend) {
                    r = toSrgb(linearToSrgb, r);
                    b = toSrgb(linearToSrgb, b);
                }
                cbHalf[y * halfW + x] = b - lum[idx];
                crHalf[y * halfW + x] = r - lum[idx];
            }
        }
        float[] halfTmp = new float[halfW * halfH];
        float[] cbBlur = new float[halfW * halfH];
        float[] crBlur = new float[halfW * halfH];
        boxBlur(cbHalf, halfTmp, cbBlur, halfW, halfH, 3);
        boxBlur(crHalf, halfTmp, crBlur, halfW, halfH, 3);
        cbHalf = null;
        crHalf = null;
        halfTmp = null;

        FinalImage fin = new FinalImage(accR, accG, accB, denom, lum, lumFine,
                lumCoarse, cbBlur, crBlur, outW, outH, halfW, halfH, opt,
                linearToSrgb);
        int finalW = opt.upscale2x ? outW * 2 : outW;
        int finalH = opt.upscale2x ? outH * 2 : outH;
        progress.onProgress("正在保存高清合成照片（" + finalW + "×" + finalH + "）…", 92);
        File viewFile = writeOutput(fin, outFile, opt, progress);
        progress.onProgress("合成完成", 100);
        return new Result(finalW, finalH, outFile.length(), frames.size(),
                dropped, sharpCoverage, heatmapName, depthName,
                uselessFrames, edgeCoverage, opt.format, opt.upscale2x,
                firstDims[0], firstDims[1], alignMeanPx,
                System.currentTimeMillis() - mergeStart,
                viewFile != null ? viewFile.getName() : "",
                viewFile != null ? viewFile.length() : 0L);
    }

    /** Row provider for the finished image in sRGB float space (0..255,
     *  may slightly exceed before soft clipping in the writers). */
    private static final class FinalImage {
        final float[] accR, accG, accB, denom, lum, lumFine, lumCoarse;
        final float[] cbBlur, crBlur, linearToSrgb;
        final int w, h, halfW, halfH;
        final Options opt;

        FinalImage(float[] accR, float[] accG, float[] accB, float[] denom,
                   float[] lum, float[] lumFine, float[] lumCoarse,
                   float[] cbBlur, float[] crBlur, int w, int h,
                   int halfW, int halfH, Options opt, float[] linearToSrgb) {
            this.accR = accR; this.accG = accG; this.accB = accB;
            this.denom = denom; this.lum = lum; this.lumFine = lumFine;
            this.lumCoarse = lumCoarse; this.cbBlur = cbBlur;
            this.crBlur = crBlur; this.w = w; this.h = h;
            this.halfW = halfW; this.halfH = halfH; this.opt = opt;
            this.linearToSrgb = linearToSrgb;
        }

        /** Fill rgb[0..w*3) with one finished row. */
        void row(int y, float[] rgb) {
            int base = y * w;
            int hy = Math.min(halfH - 1, y / 2);
            for (int x = 0; x < w; x++) {
                int idx = base + x;
                float d = denom[idx] > 0 ? denom[idx] : 1f;
                float r = accR[idx] / d, g = accG[idx] / d, b = accB[idx] / d;
                if (opt.linearBlend) {
                    r = toSrgb(linearToSrgb, r);
                    g = toSrgb(linearToSrgb, g);
                    b = toSrgb(linearToSrgb, b);
                }
                float l = lum[idx];
                // Chroma denoise: pull R/B chroma 55% toward blurred chroma.
                int hx = Math.min(halfW - 1, x / 2);
                float cb = cbBlur[hy * halfW + hx];
                float cr = crBlur[hy * halfW + hx];
                r = r * 0.45f + (l + cr) * 0.55f;
                b = b * 0.45f + (l + cb) * 0.55f;
                // Detail: fine + local contrast, faded near black/white so
                // it cannot blow highlights or amplify shadow noise.
                float headroom = Math.min(l, 255f - l) / 64f;
                if (headroom > 1f) headroom = 1f;
                if (headroom < 0f) headroom = 0f;
                float detail = ((l - lumFine[idx]) * opt.sharpen
                        + (l - lumCoarse[idx]) * 0.16f)
                        * (0.2f + 0.8f * headroom);
                r += detail;
                g += detail;
                b += detail;
                if (opt.vibrance) {
                    float mx = Math.max(r, Math.max(g, b));
                    float mn = Math.min(r, Math.min(g, b));
                    float sat = mx - mn;
                    float f = 1f + 0.16f * (1f - Math.min(1f, sat / 160f));
                    float avg = (r + g + b) / 3f;
                    r = avg + (r - avg) * f;
                    g = avg + (g - avg) * f;
                    b = avg + (b - avg) * f;
                }
                rgb[x * 3] = softClip(r);
                rgb[x * 3 + 1] = softClip(g);
                rgb[x * 3 + 2] = softClip(b);
            }
        }
    }

    /** Film-like rolloff instead of hard clipping at 0/255. */
    private static float softClip(float v) {
        if (v > 242f) {
            float over = v - 242f;
            return 242f + 13f * over / (over + 13f);
        }
        if (v < 13f) {
            float under = 13f - v;
            return 13f - 13f * under / (under + 13f);
        }
        return v;
    }

    private static float[] buildWeightLut() {
        float[] lut = new float[512];
        for (int i = 0; i < lut.length; i++) {
            lut[i] = (float) Math.pow(i / 2.0, 3.6);
        }
        return lut;
    }

    private static float[] buildSrgbToLinear() {
        float[] lut = new float[256];
        for (int i = 0; i < 256; i++) {
            lut[i] = (float) (Math.pow(i / 255.0, 2.2) * 255.0);
        }
        return lut;
    }

    private static float[] buildLinearToSrgb() {
        float[] lut = new float[1025];
        for (int i = 0; i < lut.length; i++) {
            lut[i] = (float) (Math.pow(i / 1024.0, 1.0 / 2.2) * 255.0);
        }
        return lut;
    }

    private static float toLinear(float[] lut, float v) {
        int i = clamp((int) v, 0, 254);
        float f = clamp01(v - i);
        return lut[i] * (1f - f) + lut[i + 1] * f;
    }

    private static float toSrgb(float[] lut, float v) {
        float t = clamp01(v / 255f) * 1024f;
        int i = Math.min(1023, (int) t);
        float f = t - i;
        return lut[i] * (1f - f) + lut[i + 1] * f;
    }

    // ------------------------------------------------------------------
    // Streamed output writers (PNG / TIFF16 / JPEG, optional 2x upscale)
    // ------------------------------------------------------------------

    /** Supplies finished rows at final dimensions, interpolating when the
     *  2x upscale is on. Caches the two source rows it needs. */
    private static final class RowSource {
        private final FinalImage fin;
        private final boolean upscale;
        final int width;
        final int height;
        private final float[] rowA;
        private final float[] rowB;
        private int cachedY = -2;

        RowSource(FinalImage fin, boolean upscale) {
            this.fin = fin;
            this.upscale = upscale;
            this.width = upscale ? fin.w * 2 : fin.w;
            this.height = upscale ? fin.h * 2 : fin.h;
            this.rowA = new float[fin.w * 3];
            this.rowB = new float[fin.w * 3];
        }

        /** Fill rgb[0..width*3) for final row y (float, 0..255). */
        void row(int y, float[] rgb) {
            if (!upscale) {
                fin.row(y, rgb);
                return;
            }
            // Bilinear upscale: final pixel centres map to source coords.
            float srcY = (y + 0.5f) / 2f - 0.5f;
            int y0 = clamp((int) Math.floor(srcY), 0, fin.h - 2);
            float fy = clamp01(srcY - y0);
            if (y0 != cachedY) {
                fin.row(y0, rowA);
                fin.row(Math.min(fin.h - 1, y0 + 1), rowB);
                cachedY = y0;
            }
            for (int x = 0; x < width; x++) {
                float srcX = (x + 0.5f) / 2f - 0.5f;
                int x0 = clamp((int) Math.floor(srcX), 0, fin.w - 2);
                float fx = clamp01(srcX - x0);
                for (int ch = 0; ch < 3; ch++) {
                    float top = rowA[x0 * 3 + ch] * (1 - fx)
                            + rowA[(x0 + 1) * 3 + ch] * fx;
                    float bottom = rowB[x0 * 3 + ch] * (1 - fx)
                            + rowB[(x0 + 1) * 3 + ch] * fx;
                    rgb[x * 3 + ch] = top * (1 - fy) + bottom * fy;
                }
            }
        }
    }

    /** Write the main output. For TIFF16 also write a same-size
     *  viewable companion (*_view.jpg, JPEG q97; streamed PNG if the
     *  JPEG bitmap would not fit in memory): phone galleries cannot
     *  decode 16-bit TIFF and showed a black -1x-1 entry in v5.0.
     *  Returns the companion file, or null for PNG/JPEG main output
     *  (already viewable) / if the companion could not be written. */
    private static File writeOutput(FinalImage fin, File outFile, Options opt,
                                    Progress progress) throws Exception {
        RowSource src = new RowSource(fin, opt.upscale2x);
        switch (opt.format) {
            case FORMAT_TIFF16:
                writeTiff16(src, outFile, opt, progress);
                String base = outFile.getName().replaceFirst("\\.[^.]+$", "");
                File viewJpg = new File(outFile.getParentFile(), base + "_view.jpg");
                progress.onProgress("正在生成可查看版（同尺寸 JPEG，相册可打开）…", 98);
                try {
                    writeJpeg(src, viewJpg, progress, 97);
                    return viewJpg;
                } catch (OutOfMemoryError | Exception jpegError) {
                    // Giant frames may not fit a full ARGB bitmap; the
                    // streamed PNG writer keeps memory flat.
                    System.gc();
                    //noinspection ResultOfMethodCallIgnored
                    viewJpg.delete();
                    File viewPng = new File(outFile.getParentFile(),
                            base + "_view.png");
                    try {
                        writePng(src, viewPng, opt, progress);
                        return viewPng;
                    } catch (Exception pngError) {
                        //noinspection ResultOfMethodCallIgnored
                        viewPng.delete();
                        return null; // TIFF itself is kept; caller warns.
                    }
                }
            case FORMAT_JPEG:
                writeJpeg(src, outFile, progress, 100);
                return null;
            default:
                writePng(src, outFile, opt, progress);
                return null;
        }
    }

    private static void saveProgress(Progress progress, int y, int h, String what) {
        if (y % 128 == 0 || y == h - 1) {
            progress.onProgress("正在保存" + what + "…",
                    92 + (int) (7f * (y + 1) / Math.max(1, h)));
        }
    }

    /** Streaming PNG encoder (8-bit RGB, Sub filter, zlib level 6).
     *  Memory stays flat even for 100MP+ outputs. */
    private static void writePng(RowSource src, File outFile, Options opt,
                                 Progress progress) throws Exception {
        int w = src.width, h = src.height;
        float[] rgb = new float[w * 3];
        byte[] rawRow = new byte[1 + w * 3];
        rawRow[0] = 1; // Sub filter
        Deflater deflater = new Deflater(6);
        byte[] compBuf = new byte[65536];
        try (BufferedOutputStream out = new BufferedOutputStream(
                new FileOutputStream(outFile), 1 << 20)) {
            out.write(new byte[]{(byte) 0x89, 'P', 'N', 'G', 13, 10, 26, 10});
            ByteArrayOutputStream ihdr = new ByteArrayOutputStream();
            writeIntBE(ihdr, w);
            writeIntBE(ihdr, h);
            ihdr.write(8);  // bit depth
            ihdr.write(2);  // colour type RGB
            ihdr.write(0);  // compression
            ihdr.write(0);  // filter
            ihdr.write(0);  // interlace
            writePngChunk(out, "IHDR", ihdr.toByteArray());
            writePngChunk(out, "tEXt", textChunk("Software",
                    "MacroStack 微距堆栈 v5.1"));
            if (opt.description != null && !opt.description.isEmpty()) {
                writePngChunk(out, "tEXt", textChunk("Description", opt.description));
            }
            for (int y = 0; y < h; y++) {
                if (progress.isCancelled()) throw new Exception("已取消保存");
                src.row(y, rgb);
                for (int x = 0; x < w; x++) {
                    for (int ch = 0; ch < 3; ch++) {
                        int v = clamp255(Math.round(rgb[x * 3 + ch]));
                        int left = x == 0 ? 0
                                : clamp255(Math.round(rgb[(x - 1) * 3 + ch]));
                        rawRow[1 + x * 3 + ch] = (byte) (v - left);
                    }
                }
                deflater.setInput(rawRow);
                while (!deflater.needsInput()) {
                    int n = deflater.deflate(compBuf);
                    if (n > 0) writePngChunk(out, "IDAT", compBuf, n);
                }
                saveProgress(progress, y, h, "PNG 无损照片");
            }
            deflater.finish();
            while (!deflater.finished()) {
                int n = deflater.deflate(compBuf);
                if (n > 0) writePngChunk(out, "IDAT", compBuf, n);
            }
            deflater.end();
            writePngChunk(out, "IEND", new byte[0]);
        }
    }

    private static byte[] textChunk(String key, String value) {
        byte[] k = key.getBytes(StandardCharsets.ISO_8859_1);
        byte[] v = value.getBytes(StandardCharsets.UTF_8);
        byte[] out = new byte[k.length + 1 + v.length];
        System.arraycopy(k, 0, out, 0, k.length);
        System.arraycopy(v, 0, out, k.length + 1, v.length);
        return out;
    }

    private static void writeIntBE(OutputStream out, int v) throws IOException {
        out.write((v >>> 24) & 0xFF);
        out.write((v >>> 16) & 0xFF);
        out.write((v >>> 8) & 0xFF);
        out.write(v & 0xFF);
    }

    private static void writePngChunk(OutputStream out, String type, byte[] data)
            throws IOException {
        writePngChunk(out, type, data, data.length);
    }

    private static void writePngChunk(OutputStream out, String type, byte[] data, int len)
            throws IOException {
        writeIntBE(out, len);
        byte[] typeBytes = type.getBytes(StandardCharsets.ISO_8859_1);
        out.write(typeBytes);
        out.write(data, 0, len);
        CRC32 crc = new CRC32();
        crc.update(typeBytes);
        crc.update(data, 0, len);
        writeIntBE(out, (int) crc.getValue());
    }

    /** Uncompressed 16-bit RGB TIFF, little-endian, multi-strip, streamed.
     *  6 bytes/pixel: 44MP is about 265MB, 50MP about 300MB. The 16-bit
     *  values come from the float blend, so gradations finer than 8-bit
     *  survive even though the source frames are 8-bit JPEG. */
    private static void writeTiff16(RowSource src, File outFile, Options opt,
                                    Progress progress) throws Exception {
        int w = src.width, h = src.height;
        int rowsPerStrip = 128;
        int strips = (h + rowsPerStrip - 1) / rowsPerStrip;
        long stripBytesFull = (long) rowsPerStrip * w * 6L;
        // Layout: header(8) + IFD + external arrays + strip data.
        // Tags: 256,257,258,259,262,273,277,278,279,284,305,306,282,283,296,339
        int tagCount = 16;
        long ifdSize = 2 + (long) tagCount * 12 + 4;
        long extStart = 8 + ifdSize;
        // External values: BitsPerSample(6B), StripOffsets(strips*4),
        // StripByteCounts(strips*4), Software, DateTime(20B),
        // XResolution(8B), YResolution(8B), SampleFormat(6B)
        String software = "MacroStack v5.1";
        String dateTime = new SimpleDateFormat("yyyy:MM:dd HH:mm:ss", Locale.US)
                .format(new Date());
        long bitsOff = extStart;
        long offsetsOff = bitsOff + 6;
        long countsOff = offsetsOff + (long) strips * 4;
        long softwareOff = countsOff + (long) strips * 4;
        long dateOff = softwareOff + software.length() + 1;
        if ((dateOff & 1) != 0) dateOff++;
        long xresOff = dateOff + 20;
        long yresOff = xresOff + 8;
        long sampleFmtOff = yresOff + 8;
        long dataStart = sampleFmtOff + 6;
        if ((dataStart & 1) != 0) dataStart++;
        long totalBytes = dataStart + (long) w * h * 6L;
        if (totalBytes > 0xFFFFFFFFL) {
            throw new Exception("TIFF 超过 4GB 上限，请关闭 2× 放大或调小输出");
        }

        float[] rgb = new float[w * 3];
        byte[] rowBytes = new byte[w * 6];
        try (BufferedOutputStream out = new BufferedOutputStream(
                new FileOutputStream(outFile), 1 << 20)) {
            // Header: little-endian, magic 42, IFD at offset 8.
            out.write('I'); out.write('I');
            writeShortLE(out, 42);
            writeIntLE(out, 8);
            // IFD
            writeShortLE(out, tagCount);
            writeTagLE(out, 256, 4, 1, w);              // ImageWidth LONG
            writeTagLE(out, 257, 4, 1, h);              // ImageLength
            writeTagLE(out, 258, 3, 3, (int) bitsOff);  // BitsPerSample
            writeTagLE(out, 259, 3, 1, 1);              // Compression none
            writeTagLE(out, 262, 3, 1, 2);              // Photometric RGB
            writeTagLE(out, 273, 4, strips,
                    strips == 1 ? (int) dataStart : (int) offsetsOff);
            writeTagLE(out, 277, 3, 1, 3);              // SamplesPerPixel
            writeTagLE(out, 278, 4, 1, rowsPerStrip);   // RowsPerStrip
            writeTagLE(out, 279, 4, strips,
                    strips == 1 ? (int) ((long) w * h * 6L) : (int) countsOff);
            writeTagLE(out, 282, 5, 1, (int) xresOff);  // XResolution
            writeTagLE(out, 283, 5, 1, (int) yresOff);  // YResolution
            writeTagLE(out, 284, 3, 1, 1);              // PlanarConfiguration
            writeTagLE(out, 296, 3, 1, 2);              // ResolutionUnit inch
            writeTagLE(out, 305, 2, software.length() + 1, (int) softwareOff);
            writeTagLE(out, 306, 2, 20, (int) dateOff);
            writeTagLE(out, 339, 3, 3, (int) sampleFmtOff); // SampleFormat
            writeIntLE(out, 0); // next IFD
            // External arrays, in offset order.
            writeShortLE(out, 16); writeShortLE(out, 16); writeShortLE(out, 16);
            long pos = dataStart;
            for (int s = 0; s < strips; s++) {
                writeIntLE(out, (int) pos);
                int rows = Math.min(rowsPerStrip, h - s * rowsPerStrip);
                pos += (long) rows * w * 6L;
            }
            for (int s = 0; s < strips; s++) {
                int rows = Math.min(rowsPerStrip, h - s * rowsPerStrip);
                writeIntLE(out, (int) ((long) rows * w * 6L));
            }
            out.write(software.getBytes(StandardCharsets.ISO_8859_1));
            out.write(0);
            // pad to dateOff
            long written = softwareOff + software.length() + 1;
            while (written < dateOff) { out.write(0); written++; }
            out.write(dateTime.getBytes(StandardCharsets.ISO_8859_1));
            out.write(0);
            writeIntLE(out, 72); writeIntLE(out, 1); // XResolution 72/1
            writeIntLE(out, 72); writeIntLE(out, 1); // YResolution
            writeShortLE(out, 1); writeShortLE(out, 1); writeShortLE(out, 1);
            written = sampleFmtOff + 6;
            while (written < dataStart) { out.write(0); written++; }
            // Strip data
            for (int y = 0; y < h; y++) {
                if (progress.isCancelled()) throw new Exception("已取消保存");
                src.row(y, rgb);
                for (int x = 0; x < w; x++) {
                    for (int ch = 0; ch < 3; ch++) {
                        float v = rgb[x * 3 + ch];
                        int v16 = v <= 0f ? 0
                                : v >= 255f ? 65535 : Math.round(v * 257f);
                        int o = (x * 3 + ch) * 2;
                        rowBytes[o] = (byte) (v16 & 0xFF);
                        rowBytes[o + 1] = (byte) ((v16 >>> 8) & 0xFF);
                    }
                }
                out.write(rowBytes);
                saveProgress(progress, y, h, "TIFF 巨图");
            }
        }
    }

    private static void writeShortLE(OutputStream out, int v) throws IOException {
        out.write(v & 0xFF);
        out.write((v >>> 8) & 0xFF);
    }

    private static void writeIntLE(OutputStream out, int v) throws IOException {
        out.write(v & 0xFF);
        out.write((v >>> 8) & 0xFF);
        out.write((v >>> 16) & 0xFF);
        out.write((v >>> 24) & 0xFF);
    }

    private static void writeTagLE(OutputStream out, int tag, int type,
                                   int count, int value) throws IOException {
        writeShortLE(out, tag);
        writeShortLE(out, type);
        writeIntLE(out, count);
        // Value field: inline for SHORT count 1 (low bytes), else offset.
        writeIntLE(out, value);
    }

    private static void writeJpeg(RowSource src, File outFile,
                                  Progress progress, int quality) throws Exception {
        int w = src.width, h = src.height;
        Bitmap result = Bitmap.createBitmap(w, h, Bitmap.Config.ARGB_8888);
        float[] rgb = new float[w * 3];
        int bandRows = 256;
        int[] band = new int[w * bandRows];
        for (int y0 = 0; y0 < h; y0 += bandRows) {
            if (progress.isCancelled()) {
                result.recycle();
                throw new Exception("已取消保存");
            }
            int rows = Math.min(bandRows, h - y0);
            for (int y = 0; y < rows; y++) {
                src.row(y0 + y, rgb);
                int bandBase = y * w;
                for (int x = 0; x < w; x++) {
                    int r = clamp255(Math.round(rgb[x * 3]));
                    int g = clamp255(Math.round(rgb[x * 3 + 1]));
                    int b = clamp255(Math.round(rgb[x * 3 + 2]));
                    band[bandBase + x] = 0xFF000000 | (r << 16) | (g << 8) | b;
                }
            }
            result.setPixels(band, 0, w, 0, y0, w, rows);
            saveProgress(progress, y0, h, "JPEG 照片");
        }
        boolean ok;
        try (FileOutputStream fos = new FileOutputStream(outFile)) {
            ok = result.compress(Bitmap.CompressFormat.JPEG, quality, fos);
        }
        result.recycle();
        if (!ok || outFile.length() == 0) {
            throw new IOException("JPEG 保存失败，请改用 PNG 或 TIFF 格式");
        }
    }

    // ------------------------------------------------------------------
    // Alignment: translation + scale (focus breathing) + small rotation,
    // coarse (320px) then refined at 640px for sub-pixel accuracy.
    // aligned(x,y) = frame(c + R(angle) * (x-c) * scale + d)
    // ------------------------------------------------------------------
    private static final class Alignment {
        float dx;
        float dy;
        float scale = 1f;
        float angle = 0f; // radians
    }

    private static Alignment[] computeAlignments(List<File> frames, int workW, int workH,
                                                 Progress progress) throws Exception {
        Alignment[] result = alignAtSize(frames, workW, workH, 320, progress);
        // Refine at higher resolution around the coarse solution.
        try {
            refineAlignments(frames, workW, workH, result, progress);
        } catch (Exception ignored) {
            // Coarse alignment is already usable; refinement is a bonus.
        }
        return result;
    }

    private static Alignment[] alignAtSize(List<File> frames, int workW, int workH,
                                           int thumbW, Progress progress) throws Exception {
        int thumbH = Math.max(48, Math.round(thumbW * (float) workH / workW));
        List<int[]> grads = new ArrayList<>();
        for (File f : frames) {
            Bitmap bmp = decodeScaled(f, thumbW, thumbH);
            int[] px = new int[thumbW * thumbH];
            bmp.getPixels(px, 0, thumbW, 0, 0, thumbW, thumbH);
            bmp.recycle();
            grads.add(gradientMag(px, thumbW, thumbH));
        }
        int refIdx = frames.size() / 2;
        int[] ref = grads.get(refIdx);
        Alignment[] result = new Alignment[frames.size()];
        float ratioX = (float) workW / thumbW;
        float ratioY = (float) workH / thumbH;
        float tcx = thumbW / 2f;
        float tcy = thumbH / 2f;
        int maxShift = 12;

        for (int i = 0; i < frames.size(); i++) {
            Alignment a = new Alignment();
            result[i] = a;
            if (progress != null) {
                progress.onProgress("正在对齐 " + (i + 1) + "/" + frames.size() + " 张…",
                        3 + (int) (4f * i / Math.max(1, frames.size())));
            }
            if (i == refIdx) continue;
            int[] cur = grads.get(i);

            long best = Long.MAX_VALUE;
            double bestScore = Double.MAX_VALUE;
            int bestDx = 0, bestDy = 0;
            long[][] errGrid = new long[maxShift * 2 + 1][maxShift * 2 + 1];
            for (int dy = -maxShift; dy <= maxShift; dy++) {
                for (int dx = -maxShift; dx <= maxShift; dx++) {
                    long err = 0;
                    int count = 0;
                    for (int y = maxShift; y < thumbH - maxShift; y += 2) {
                        int refBase = y * thumbW;
                        int curBase = (y + dy) * thumbW + dx;
                        for (int x = maxShift; x < thumbW - maxShift; x += 2) {
                            err += Math.abs(ref[refBase + x] - cur[curBase + x]);
                            count++;
                        }
                    }
                    long mean = count > 0 ? err / count : Long.MAX_VALUE;
                    errGrid[dy + maxShift][dx + maxShift] = mean;
                    double score = mean + 0.45 * (Math.abs(dx) + Math.abs(dy));
                    if (score < bestScore) {
                        bestScore = score;
                        best = mean;
                        bestDx = dx;
                        bestDy = dy;
                    }
                }
            }

            float bestScale = 1f;
            double bestScaleErr = Double.MAX_VALUE;
            for (int sIdx = -10; sIdx <= 10; sIdx++) {
                float s = 1f + sIdx * 0.0015f;
                double score = warpError(ref, cur, thumbW, thumbH, tcx, tcy,
                        bestDx, bestDy, s, 0f) + Math.abs(sIdx) * 0.06;
                if (score < bestScaleErr) {
                    bestScaleErr = score;
                    bestScale = s;
                }
            }
            // Small rotation search (hand-held tilt between frames).
            float bestAngle = 0f;
            double bestAngleErr = bestScaleErr;
            for (int aIdx = -4; aIdx <= 4; aIdx++) {
                if (aIdx == 0) continue;
                float ang = aIdx * 0.0025f; // up to ~0.57 degrees
                double score = warpError(ref, cur, thumbW, thumbH, tcx, tcy,
                        bestDx, bestDy, bestScale, ang) + Math.abs(aIdx) * 0.05;
                if (score < bestAngleErr) {
                    bestAngleErr = score;
                    bestAngle = ang;
                }
            }
            float subX = parabolic(errGrid, bestDx, bestDy, maxShift, true);
            float subY = parabolic(errGrid, bestDx, bestDy, maxShift, false);
            a.dx = (bestDx + subX) * ratioX;
            a.dy = (bestDy + subY) * ratioY;
            a.scale = bestScale;
            a.angle = bestAngle;
        }
        return result;
    }

    /** Refine each alignment at 640px around the coarse solution:
     *  translation +-3px, scale +-0.003, angle +-0.005 rad. */
    private static void refineAlignments(List<File> frames, int workW, int workH,
                                         Alignment[] result, Progress progress)
            throws Exception {
        int thumbW = 640;
        int thumbH = Math.max(96, Math.round(thumbW * (float) workH / workW));
        int refIdx = frames.size() / 2;
        Bitmap refBmp = decodeScaled(frames.get(refIdx), thumbW, thumbH);
        int[] refPx = new int[thumbW * thumbH];
        refBmp.getPixels(refPx, 0, thumbW, 0, 0, thumbW, thumbH);
        refBmp.recycle();
        int[] ref = gradientMag(refPx, thumbW, thumbH);
        float ratioX = (float) workW / thumbW;
        float ratioY = (float) workH / thumbH;
        float tcx = thumbW / 2f;
        float tcy = thumbH / 2f;
        for (int i = 0; i < frames.size(); i++) {
            if (i == refIdx) continue;
            if (progress != null && progress.isCancelled()) return;
            Bitmap bmp = decodeScaled(frames.get(i), thumbW, thumbH);
            int[] px = new int[thumbW * thumbH];
            bmp.getPixels(px, 0, thumbW, 0, 0, thumbW, thumbH);
            bmp.recycle();
            int[] cur = gradientMag(px, thumbW, thumbH);
            Alignment a = result[i];
            float baseDx = a.dx / ratioX;
            float baseDy = a.dy / ratioY;
            double bestErr = warpError(ref, cur, thumbW, thumbH, tcx, tcy,
                    baseDx, baseDy, a.scale, a.angle);
            float bestDx = baseDx, bestDy = baseDy;
            for (int dy = -3; dy <= 3; dy++) {
                for (int dx = -3; dx <= 3; dx++) {
                    if (dx == 0 && dy == 0) continue;
                    double err = warpError(ref, cur, thumbW, thumbH, tcx, tcy,
                            baseDx + dx, baseDy + dy, a.scale, a.angle)
                            + 0.08 * (Math.abs(dx) + Math.abs(dy));
                    if (err < bestErr) {
                        bestErr = err;
                        bestDx = baseDx + dx;
                        bestDy = baseDy + dy;
                    }
                }
            }
            float bestScale = a.scale;
            for (int sIdx = -4; sIdx <= 4; sIdx++) {
                if (sIdx == 0) continue;
                float s = a.scale + sIdx * 0.00075f;
                double err = warpError(ref, cur, thumbW, thumbH, tcx, tcy,
                        bestDx, bestDy, s, a.angle) + Math.abs(sIdx) * 0.04;
                if (err < bestErr) {
                    bestErr = err;
                    bestScale = s;
                }
            }
            float bestAngle = a.angle;
            for (int aIdx = -2; aIdx <= 2; aIdx++) {
                if (aIdx == 0) continue;
                float ang = a.angle + aIdx * 0.00125f;
                double err = warpError(ref, cur, thumbW, thumbH, tcx, tcy,
                        bestDx, bestDy, bestScale, ang) + Math.abs(aIdx) * 0.04;
                if (err < bestErr) {
                    bestErr = err;
                    bestAngle = ang;
                }
            }
            a.dx = bestDx * ratioX;
            a.dy = bestDy * ratioY;
            a.scale = bestScale;
            a.angle = bestAngle;
        }
    }

    /** Mean absolute gradient difference under a warp, sampled every 2px. */
    private static double warpError(int[] ref, int[] cur, int w, int h,
                                    float cx, float cy, float dx, float dy,
                                    float scale, float angle) {
        float cosA = (float) Math.cos(angle);
        float sinA = (float) Math.sin(angle);
        long err = 0;
        int count = 0;
        int margin = 14;
        for (int y = margin; y < h - margin; y += 2) {
            float dyC = (y - cy) * scale;
            int refBase = y * w;
            for (int x = margin; x < w - margin; x += 2) {
                float dxC = (x - cx) * scale;
                int sx = Math.round(cx + dxC * cosA - dyC * sinA + dx);
                int sy = Math.round(cy + dxC * sinA + dyC * cosA + dy);
                if (sx < 0 || sx >= w || sy < 0 || sy >= h) continue;
                err += Math.abs(ref[refBase + x] - cur[sy * w + sx]);
                count++;
            }
        }
        return count > 0 ? (double) err / count : Double.MAX_VALUE;
    }

    private static float parabolic(long[][] grid, int bx, int by, int maxShift, boolean xAxis) {
        int gx = bx + maxShift;
        int gy = by + maxShift;
        if (gx <= 0 || gy <= 0 || gx >= grid[0].length - 1 || gy >= grid.length - 1) return 0f;
        double c = grid[gy][gx];
        double l = xAxis ? grid[gy][gx - 1] : grid[gy - 1][gx];
        double r = xAxis ? grid[gy][gx + 1] : grid[gy + 1][gx];
        double denom = l - 2 * c + r;
        if (denom <= 0) return 0f;
        double offset = 0.5 * (l - r) / denom;
        return (float) Math.max(-1.0, Math.min(1.0, offset));
    }

    private static int[] gradientMag(int[] px, int w, int h) {
        int[] gray = new int[w * h];
        for (int i = 0; i < px.length; i++) gray[i] = luminance(px[i]);
        int[] grad = new int[w * h];
        for (int y = 1; y < h - 1; y++) {
            int base = y * w;
            for (int x = 1; x < w - 1; x++) {
                int gx = gray[base + x + 1] - gray[base + x - 1];
                int gy = gray[base + w + x] - gray[base - w + x];
                grad[base + x] = Math.abs(gx) + Math.abs(gy);
            }
        }
        return grad;
    }

    /** |Laplacian| + Sobel magnitude, row-streaming luminance.
     *  Noise floor adapts to brightness: dark areas get a higher floor so
     *  sensor noise cannot masquerade as sharp detail there. */
    private static void focusMeasure(int[] px, int w, int h, float[] out) {
        int[] prev = new int[w];
        int[] cur = new int[w];
        int[] next = new int[w];
        for (int x = 0; x < w; x++) {
            cur[x] = luminance(px[x]);
            next[x] = luminance(px[w + x]);
        }
        for (int y = 0; y < h; y++) {
            int base = y * w;
            if (y == 0 || y == h - 1) {
                for (int x = 0; x < w; x++) out[base + x] = 0f;
            } else {
                out[base] = 0f;
                out[base + w - 1] = 0f;
                for (int x = 1; x < w - 1; x++) {
                    int lap = 4 * cur[x] - cur[x - 1] - cur[x + 1] - prev[x] - next[x];
                    int gx = (prev[x + 1] + 2 * cur[x + 1] + next[x + 1])
                            - (prev[x - 1] + 2 * cur[x - 1] + next[x - 1]);
                    int gy = (next[x - 1] + 2 * next[x] + next[x + 1])
                            - (prev[x - 1] + 2 * prev[x] + prev[x + 1]);
                    float v = Math.abs(lap)
                            + 0.22f * (Math.abs(gx) + Math.abs(gy));
                    float floor = 6f + (255 - cur[x]) * 0.022f;
                    out[base + x] = v <= floor ? 0f : v - floor;
                }
            }
            int[] recycle = prev;
            prev = cur;
            cur = next;
            next = recycle;
            if (y + 2 < h) {
                int nb = (y + 2) * w;
                for (int x = 0; x < w; x++) next[x] = luminance(px[nb + x]);
            }
        }
    }

    private static void boxBlur(float[] src, float[] tmp, float[] dst, int w, int h, int radius) {
        int window = radius * 2 + 1;
        for (int y = 0; y < h; y++) {
            int base = y * w;
            float sum = 0f;
            for (int x = -radius; x <= radius; x++) sum += src[base + clamp(x, 0, w - 1)];
            for (int x = 0; x < w; x++) {
                tmp[base + x] = sum / window;
                sum -= src[base + clamp(x - radius, 0, w - 1)];
                sum += src[base + clamp(x + radius + 1, 0, w - 1)];
            }
        }
        for (int x = 0; x < w; x++) {
            float sum = 0f;
            for (int y = -radius; y <= radius; y++) sum += tmp[clamp(y, 0, h - 1) * w + x];
            for (int y = 0; y < h; y++) {
                dst[y * w + x] = sum / window;
                sum -= tmp[clamp(y - radius, 0, h - 1) * w + x];
                sum += tmp[clamp(y + radius + 1, 0, h - 1) * w + x];
            }
        }
    }

    // ------------------------------------------------------------------
    // Decoding helpers (EXIF orientation aware, incl. transpose variants)
    // ------------------------------------------------------------------
    static int[] orientedDims(File f) throws IOException {
        BitmapFactory.Options opts = new BitmapFactory.Options();
        opts.inJustDecodeBounds = true;
        BitmapFactory.decodeFile(f.getAbsolutePath(), opts);
        if (opts.outWidth <= 0 || opts.outHeight <= 0) {
            throw new IOException("无法读取照片尺寸: " + f.getName()
                    + "（可能是 RAW/DNG 等不支持的格式）");
        }
        int orientation = readOrientation(f);
        boolean swap = orientation == ExifInterface.ORIENTATION_ROTATE_90
                || orientation == ExifInterface.ORIENTATION_ROTATE_270
                || orientation == ExifInterface.ORIENTATION_TRANSPOSE
                || orientation == ExifInterface.ORIENTATION_TRANSVERSE;
        return swap ? new int[]{opts.outHeight, opts.outWidth}
                : new int[]{opts.outWidth, opts.outHeight};
    }

    static Bitmap decodeScaled(File f, int targetW, int targetH) throws IOException {
        BitmapFactory.Options opts = new BitmapFactory.Options();
        opts.inJustDecodeBounds = true;
        BitmapFactory.decodeFile(f.getAbsolutePath(), opts);
        int sample = 1;
        while (opts.outWidth / (sample * 2) >= targetW
                && opts.outHeight / (sample * 2) >= targetH) {
            sample *= 2;
        }
        opts.inJustDecodeBounds = false;
        opts.inSampleSize = sample;
        opts.inPreferredConfig = Bitmap.Config.ARGB_8888;
        Bitmap bmp = BitmapFactory.decodeFile(f.getAbsolutePath(), opts);
        if (bmp == null) throw new IOException("无法解码照片: " + f.getName());

        int orientation = readOrientation(f);
        Matrix matrix = new Matrix();
        switch (orientation) {
            case ExifInterface.ORIENTATION_ROTATE_90: matrix.postRotate(90); break;
            case ExifInterface.ORIENTATION_ROTATE_180: matrix.postRotate(180); break;
            case ExifInterface.ORIENTATION_ROTATE_270: matrix.postRotate(270); break;
            case ExifInterface.ORIENTATION_FLIP_HORIZONTAL: matrix.postScale(-1, 1); break;
            case ExifInterface.ORIENTATION_FLIP_VERTICAL: matrix.postScale(1, -1); break;
            case ExifInterface.ORIENTATION_TRANSPOSE:
                matrix.postRotate(90); matrix.postScale(-1, 1); break;
            case ExifInterface.ORIENTATION_TRANSVERSE:
                matrix.postRotate(270); matrix.postScale(-1, 1); break;
            default: break;
        }
        if (!matrix.isIdentity()) {
            Bitmap rotated = Bitmap.createBitmap(bmp, 0, 0, bmp.getWidth(), bmp.getHeight(), matrix, true);
            if (rotated != bmp) bmp.recycle();
            bmp = rotated;
        }
        if (bmp.getWidth() != targetW || bmp.getHeight() != targetH) {
            Bitmap scaled = Bitmap.createScaledBitmap(bmp, targetW, targetH, true);
            if (scaled != bmp) bmp.recycle();
            bmp = scaled;
        }
        return bmp;
    }

    private static int readOrientation(File f) {
        try {
            ExifInterface exif = new ExifInterface(f.getAbsolutePath());
            return exif.getAttributeInt(ExifInterface.TAG_ORIENTATION,
                    ExifInterface.ORIENTATION_NORMAL);
        } catch (IOException e) {
            return ExifInterface.ORIENTATION_NORMAL;
        }
    }

    private static float clamp01(float v) {
        return v < 0f ? 0f : Math.min(v, 1f);
    }

    private static float bilinear(float[] arr, int row0, int row1, int x0, float fx, float fy) {
        float top = arr[row0 + x0] * (1 - fx) + arr[row0 + x0 + 1] * fx;
        float bottom = arr[row1 + x0] * (1 - fx) + arr[row1 + x0 + 1] * fx;
        return top * (1 - fy) + bottom * fy;
    }

    private static float bilinearChannel(int[] px, int row0, int row1, int x0,
                                         float fx, float fy, int shift) {
        float top = ((px[row0 + x0] >> shift) & 0xFF) * (1 - fx)
                + ((px[row0 + x0 + 1] >> shift) & 0xFF) * fx;
        float bottom = ((px[row1 + x0] >> shift) & 0xFF) * (1 - fx)
                + ((px[row1 + x0 + 1] >> shift) & 0xFF) * fx;
        return top * (1 - fy) + bottom * fy;
    }

    private static Bitmap buildHeatmap(byte[] bestIdx, int outW, int outH, int total) {
        return buildHeatmap(bestIdx, outW, outH, total, 360);
    }

    /** Downsampled sharpest-frame grid, 5x5-median smoothed so depth
     *  speckles don't speckle the heatmap/depth map. */
    private static int[] sampledBestGrid(byte[] bestIdx, int outW, int outH, int hw, int hh) {
        int[] grid = new int[hw * hh];
        for (int y = 0; y < hh; y++) {
            int sy = y * outH / hh;
            for (int x = 0; x < hw; x++) {
                grid[y * hw + x] = bestIdx[sy * outW + x * outW / hw] & 0xFF;
            }
        }
        int[] smooth = grid.clone();
        int[] window = new int[25];
        for (int y = 2; y < hh - 2; y++) {
            for (int x = 2; x < hw - 2; x++) {
                int k = 0;
                for (int dy = -2; dy <= 2; dy++) {
                    for (int dx = -2; dx <= 2; dx++) {
                        window[k++] = grid[(y + dy) * hw + x + dx];
                    }
                }
                java.util.Arrays.sort(window);
                smooth[y * hw + x] = window[12];
            }
        }
        return smooth;
    }

    private static Bitmap buildHeatmap(byte[] bestIdx, int outW, int outH, int total, int hw) {
        int hh = Math.max(48, Math.round(hw * (float) outH / outW));
        int[] grid = sampledBestGrid(bestIdx, outW, outH, hw, hh);
        int[] px = new int[hw * hh];
        for (int i = 0; i < px.length; i++) {
            float t = total <= 1 ? 0f : grid[i] / (float) (total - 1);
            px[i] = heatColor(t);
        }
        return Bitmap.createBitmap(px, hw, hh, Bitmap.Config.ARGB_8888);
    }

    private static Bitmap buildDepthMap(byte[] bestIdx, int outW, int outH, int total, int hw) {
        int hh = Math.max(48, Math.round(hw * (float) outH / outW));
        int[] grid = sampledBestGrid(bestIdx, outW, outH, hw, hh);
        int[] px = new int[hw * hh];
        for (int i = 0; i < px.length; i++) {
            float t = total <= 1 ? 0f : grid[i] / (float) (total - 1);
            int g = Math.round(255f * (1f - t)); // bright = nearest frame
            px[i] = 0xFF000000 | (g << 16) | (g << 8) | g;
        }
        return Bitmap.createBitmap(px, hw, hh, Bitmap.Config.ARGB_8888);
    }

    private static int heatColor(float t) {
        float[][] stops = {
                {0.00f, 20, 10, 60},
                {0.35f, 120, 20, 120},
                {0.65f, 220, 70, 40},
                {0.85f, 250, 160, 30},
                {1.00f, 255, 240, 160},
        };
        for (int i = 1; i < stops.length; i++) {
            if (t <= stops[i][0]) {
                float f = (t - stops[i - 1][0]) / (stops[i][0] - stops[i - 1][0]);
                int r = Math.round(stops[i - 1][1] + (stops[i][1] - stops[i - 1][1]) * f);
                int g = Math.round(stops[i - 1][2] + (stops[i][2] - stops[i - 1][2]) * f);
                int b = Math.round(stops[i - 1][3] + (stops[i][3] - stops[i - 1][3]) * f);
                return 0xFF000000 | (r << 16) | (g << 8) | b;
            }
        }
        return 0xFFFFF0A0;
    }

    private static int luminance(int c) {
        return (((c >> 16) & 0xFF) * 299 + ((c >> 8) & 0xFF) * 587 + (c & 0xFF) * 114) / 1000;
    }

    private static int clamp(int v, int lo, int hi) {
        return v < lo ? lo : Math.min(v, hi);
    }

    private static int clamp255(int v) {
        return v < 0 ? 0 : Math.min(v, 255);
    }
}
