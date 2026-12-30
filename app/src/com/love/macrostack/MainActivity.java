package com.love.macrostack;

import android.Manifest;
import android.app.Activity;
import android.app.AlertDialog;
import android.content.ContentValues;
import android.content.Context;
import android.content.ClipData;
import android.content.ClipboardManager;
import android.content.Intent;
import android.content.SharedPreferences;
import android.content.pm.PackageManager;
import android.graphics.Bitmap;
import android.graphics.BitmapFactory;
import android.graphics.Canvas;
import android.graphics.Color;
import android.graphics.ImageFormat;
import android.graphics.Matrix;
import android.graphics.Paint;
import android.graphics.PixelFormat;
import android.graphics.Rect;
import android.graphics.RectF;
import android.graphics.SurfaceTexture;
import android.graphics.RenderEffect;
import android.graphics.Shader;
import android.graphics.drawable.GradientDrawable;
import android.hardware.Sensor;
import android.hardware.SensorEvent;
import android.hardware.SensorEventListener;
import android.hardware.SensorManager;
import android.hardware.camera2.CameraAccessException;
import android.hardware.camera2.CameraCaptureSession;
import android.hardware.camera2.CameraCharacteristics;
import android.hardware.camera2.CameraDevice;
import android.hardware.camera2.CameraMetadata;
import android.hardware.camera2.CameraManager;
import android.hardware.camera2.CaptureFailure;
import android.hardware.camera2.CaptureRequest;
import android.hardware.camera2.CaptureResult;
import android.hardware.camera2.TotalCaptureResult;
import android.hardware.camera2.params.Face;
import android.hardware.camera2.params.MeteringRectangle;
import android.hardware.camera2.params.OutputConfiguration;
import android.hardware.camera2.params.SessionConfiguration;
import android.hardware.camera2.params.StreamConfigurationMap;
import android.media.ExifInterface;
import android.media.Image;
import android.media.ImageReader;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.os.Environment;
import android.os.StatFs;
import android.os.Handler;
import android.os.HandlerThread;
import android.os.Looper;
import android.os.VibrationEffect;
import android.os.Vibrator;
import android.provider.MediaStore;
import android.util.Range;
import android.util.SizeF;
import android.util.Size;
import android.view.Gravity;
import android.view.KeyEvent;
import android.view.MotionEvent;
import android.view.Surface;
import android.view.TextureView;
import android.view.WindowManager;
import android.view.View;
import android.view.ViewGroup;
import android.widget.Button;
import android.widget.FrameLayout;
import android.widget.HorizontalScrollView;
import android.widget.ImageView;
import android.widget.LinearLayout;
import android.widget.ProgressBar;
import android.widget.ScrollView;
import android.widget.SeekBar;
import android.widget.TextView;
import android.widget.Toast;

import java.io.File;
import java.io.FileInputStream;
import java.io.FileOutputStream;
import java.io.InputStream;
import java.io.OutputStream;
import java.nio.ByteBuffer;
import java.text.SimpleDateFormat;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Date;
import java.util.List;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.CountDownLatch;
import java.util.concurrent.Executor;
import java.util.concurrent.Executors;
import java.util.concurrent.TimeUnit;
import java.util.concurrent.atomic.AtomicInteger;

/**
 * 微距堆栈 v2 — design learned from iOS stackers (Sharp / Zeus / Bloom /
 * CameraPixels) and their user feedback:
 *  - Full-screen camera, one big shutter, plain-language choices.
 *  - Tap the subject (or auto-detect it) and stack automatically around
 *    its focus distance; depth presets instead of raw parameters.
 *  - A/B near-far precise mode for advanced users (Sharp-style).
 *  - High-resolution capture + full-size merge export (no 2048px cap).
 *  - Steady-hand assist, focus peaking, cache cleanup, result preview.
 */
public class MainActivity extends Activity implements SensorEventListener {

    private static final int REQ_CAMERA = 1001;
    private static final int REQ_IMPORT = 1002;

    private static final int ORANGE = Color.rgb(46, 230, 107);
    private static final int GREEN = Color.rgb(60, 220, 140);
    // Frosted-glass palette: translucent dark panels, hairline light
    // borders, soft shadows; the preview shows through dimmed.
    private static final int PANEL = Color.argb(168, 18, 22, 28);
    private static final int CHIP_BG = Color.argb(120, 52, 60, 72);
    private static final int GLASS_STROKE = Color.argb(90, 255, 255, 255);
    private static final int TEXT_DIM = Color.rgb(178, 190, 202);

    // Depth presets: label, frames, half-span in diopters around subject.
    private static final String[] DEPTH_LABELS = {"浅 15张", "标准 25张", "深 40张", "超深 60张"};
    private static final int[] DEPTH_FRAMES = {15, 25, 40, 60};
    private static final float[] DEPTH_HALF_SPAN = {0.7f, 1.3f, 2.3f, 3.6f};

    // UI
    private TextureView previewView;
    private ImageView peakingView;
    private ReticleView reticleView;
    private View gridView;
    private TextView statusPill;
    private TextView counterText;
    private LinearLayout lensRow;
    private LinearLayout zoomRow;
    private LinearLayout depthRow;
    private LinearLayout precisePanel;
    private Button autoModeBtn;
    private Button preciseModeBtn;
    private Button shutterButton;
    private Button torchButton;
    private SeekBar focusBar;
    private TextView focusLabel;
    private TextView rangeLabel;
    private ProgressBar progressBar;
    private FrameLayout resultOverlay;
    private ImageView resultImage;
    private TextView resultInfo;
    private Uri lastResultUri;
    private TextView paramsText;
    private LinearLayout filmstripRow;
    private HorizontalScrollView filmstripScroll;
    private FrameLayout stackingOverlay;
    private ImageView heatmapImage;
    private TextView stackingText;
    private ProgressBar stackingProgress;
    private volatile boolean cancelMerge = false;
    private boolean outputPng = true;
    private boolean lowNoiseCapture = true;
    private volatile int lastIso = 0;
    private volatile long lastExposureNs = 0;
    private long lastParamsUiAt = 0;
    private Button peakingButton;
    private RangeSliderView rangeSlider;
    private SubjectBoxView subjectBoxView;
    private float[] subjectRect; // normalized l,t,r,b in preview coords
    private boolean drawBoxMode = false;
    private Button manualBoxButton;
    private float dragStartX, dragStartY;
    private int[] trackTemplate;
    private int trackTemplateW;
    private int trackTemplateH;
    private long lastTrackAfAt = 0;

    // Settings
    private boolean preciseMode = false;
    private int depthIndex = 1;
    private int manualFrames = 0; // 0 = follow depth preset
    private int outputLongEdge = 16384;
    private boolean captureHighest = true;
    private boolean peakingEnabled = true;
    private boolean steadyWait = true;
    private int startDelaySec = 2;
    private boolean torchOn = false;
    private boolean gridEnabled = false;
    private int gridMode = 0; // 0 off, 1 thirds, 2 thirds + center cross
    private boolean histogramEnabled = true;
    private int peakingSensitivity = 1; // 0 low, 1 medium, 2 high
    private boolean zebraEnabled = true;
    private int focusDistribution = 0; // 0 near-dense, 1 uniform, 2 far-dense
    private long lastTapAt = 0;
    private ImageView resultSingleImage;
    private SeekBar compareSlider;
    private String mergeEtaText = "";
    private HistogramView histogramView;
    private TextView levelText;
    private TextView pixelInfoText;
    private ImageView stackingBackdrop;
    private ImageView resultBackdrop;
    private LinearLayout topContainerView;
    private LinearLayout bottomPanelView;
    private float lastPinchDist = 0f;
    private long lastZoomUiAt = 0;
    private float resultScale = 1f;
    private float resultTransX = 0f;
    private float resultTransY = 0f;
    private float lastResultPinch = 0f;
    private boolean flickerOn = false;
    private boolean flickerShowSingle = false;
    private ImageView loupeImage;
    private long lastLevelUiAt = 0;
    private long lastTrackLostAt = 0;
    private File lastMergedFile;
    private File lastViewFile;   // viewable companion of a TIFF16 giant
    private Uri lastGiantUri;    // gallery uri of the TIFF16 giant itself
    private Button shareGiantBtn;
    private String lensDiagText = "";
    private String resultInfoFull = "";
    private volatile String lowNoiseStatus = "未评估";
    // UI state machine: capture / stacking / result are mutually
    // exclusive. v5.0 let elevated glass panels draw over the result
    // overlay, so shooting controls and result text overlapped.
    private static final int UI_CAPTURE = 0;
    private static final int UI_STACKING = 1;
    private static final int UI_RESULT = 2;
    private int uiState = UI_CAPTURE;
    private File lastSingleFile;
    private int exposureCompensation = 0; // in EV steps of the device
    private int outputFormat = Stacker.FORMAT_PNG; // PNG default, TIFF16 giant, JPEG
    private boolean upscale2x = false;
    private int sharpenLevel = 1; // 0 weak, 1 medium, 2 strong
    private int peakingColor = 0; // 0 green, 1 red, 2 white
    private int loupeZoom = 3;
    private boolean autoFrames = false;
    private boolean jpegQuality100 = true;
    private boolean vibranceEnabled = true;
    private boolean linearBlendEnabled = true;
    private boolean countdownBuzz = true;
    private final Map<String, String> selectedSizeByLens = new HashMap<>();
    private String savedLensKey = "";
    private volatile Size lastActualCaptureSize = null;
    private volatile int lastPixelModeActual = -1;
    private String lastDiagText = "";

    // Camera state
    private CameraManager cameraManager;
    private final List<LensInfo> lenses = new ArrayList<>();
    private LensInfo currentLens;
    private CameraDevice cameraDevice;
    private CameraCaptureSession captureSession;
    private ImageReader imageReader;
    private ImageReader yuvReader;
    private Surface previewSurface;
    private Size previewSize;
    private Size captureSize;
    private HandlerThread cameraThread;
    private Handler cameraHandler;
    private final Handler uiHandler = new Handler(Looper.getMainLooper());
    private final Executor sessionExecutor = Executors.newSingleThreadExecutor();

    private float maxDiopters = 0f;
    private float manualFocusDiopters = 0f;
    private float nearDiopters = 0f;
    private float farDiopters = 0f;
    private float zoomRatio = 1f;
    private boolean aeLockAvailable = false;
    private boolean awbLockAvailable = false;
    private boolean faceDetectAvailable = false;

    private enum AfState { CONTINUOUS, TAP, MANUAL }
    private volatile AfState afState = AfState.CONTINUOUS;
    private volatile MeteringRectangle tapRegion = null;
    private volatile float subjectDiopters = 0f;
    private volatile boolean subjectLocked = false;
    private volatile int lastAfState = CaptureResult.CONTROL_AF_STATE_INACTIVE;
    private volatile int lastLensState = CaptureResult.LENS_STATE_STATIONARY;
    private volatile Rect lastCropRegion = null;
    private volatile boolean busy = false;
    private volatile boolean sessionReady = false;
    private int sessionAttempt = 0;
    private int reopenToken = 0;
    private volatile boolean sessionPixelMode = false;
    private volatile boolean sessionPhysical = false;
    private long lastFaceFocusAt = 0;
    private long lastPeakingAt = 0;

    // Steadiness
    private SensorManager sensorManager;
    private double accelEma = 9.81;
    private volatile double shakeLevel = 0;

    /** One selectable capture size for a lens, tagged with where the
     *  device advertised it: 0 standard, 1 high-resolution list,
     *  2 maximum-resolution (ultra-high-res sensor) mode. */
    private static final class SizeOption {
        final Size size;
        final int source;

        SizeOption(Size size, int source) {
            this.size = size;
            this.source = source;
        }

        double mp() {
            return size.getWidth() * (double) size.getHeight() / 1_000_000.0;
        }

        String sourceLabel() {
            return source == 2 ? "最高分辨率模式"
                    : source == 1 ? "高分辨率" : "标准";
        }

        String label() {
            float ratio = (float) size.getWidth() / size.getHeight();
            String ratioLabel = Math.abs(ratio - 4f / 3f) < 0.04f ? "4:3"
                    : Math.abs(ratio - 16f / 9f) < 0.04f ? "16:9"
                    : Math.abs(ratio - 1f) < 0.04f ? "1:1"
                    : String.format(Locale.US, "%.2f:1", ratio);
            return size.getWidth() + "×" + size.getHeight()
                    + String.format(Locale.US, " · %.1fMP · ", mp())
                    + ratioLabel + " · " + sourceLabel();
        }
    }

    private static final class LensInfo {
        String id;            // characteristics id (physical or logical)
        String openId;        // id passed to openCamera (logical parent)
        String physicalId;    // non-null when this is a physical sub-lens
        float focalMm;
        float equivFocalMm;
        float minFocusDiopters;
        int sensorOrientation;
        Range<Float> zoomRange;
        Rect activeArray;
        boolean ultraHighRes;
        boolean manualSensor;
        int focusCalibration = -1;
        float[] apertures;
        Range<Integer> isoRange;
        Size sensorPixelArray;
        Size maxSensorPixelArray;
        String typeName = "镜头";
        final List<SizeOption> sizes = new ArrayList<>();
        SizeOption chosen;
        boolean physicalUnsupported = false;
        boolean pixelModeUnsupported = false;
        CameraCharacteristics characteristics;
        CameraCharacteristics logicalCharacteristics;

        String key() {
            return openId + "/" + (physicalId == null ? "" : physicalId);
        }

        double maxMp() {
            double best = 0;
            for (SizeOption o : sizes) best = Math.max(best, o.mp());
            return best;
        }

        boolean manualFocus() {
            return minFocusDiopters > 0;
        }

        String nearLabel() {
            if (minFocusDiopters <= 0) return "无手动对焦";
            if (focusCalibration == CameraMetadata
                    .LENS_INFO_FOCUS_DISTANCE_CALIBRATION_UNCALIBRATED) {
                return "可手动对焦（距离未校准）";
            }
            return String.format(Locale.US, "最近%.0fcm", 100f / minFocusDiopters);
        }

        String label() {
            // Compact chip: type + focal + MP, so ultra-wide/main/tele
            // all fit the 360dp row without horizontal scrolling hiding
            // the main camera (v5.0 chips were too wide). Near-focus
            // and manual-focus details live in detailLabel()/picker.
            String focal = focalMm > 0
                    ? String.format(Locale.US, "%.1f", focalMm) : "?";
            String type = "超广角".equals(typeName) ? "超广" : typeName;
            return type + focal + String.format(Locale.US, "·%.0fMP", maxMp());
        }

        String detailLabel() {
            StringBuilder sb = new StringBuilder();
            sb.append(typeName);
            if (physicalId != null) sb.append("（物理镜头）");
            sb.append(String.format(Locale.US, " · %.1fmm", focalMm));
            if (equivFocalMm > 0) {
                sb.append(String.format(Locale.US, "（等效%.0fmm）", equivFocalMm));
            }
            sb.append(String.format(Locale.US, "\n最高 %.1fMP", maxMp()));
            if (chosen != null) {
                sb.append(" · 当前选择 ").append(chosen.size.getWidth())
                        .append("×").append(chosen.size.getHeight());
            }
            sb.append(" · ").append(nearLabel());
            sb.append(manualFocus() ? " · 手动对焦✓" : " · 手动对焦✗");
            if (apertures != null && apertures.length > 0) {
                sb.append(String.format(Locale.US, " · f/%.1f", apertures[0]));
            }
            return sb.toString();
        }
    }

    // ---------------------------------------------------------------
    // Lifecycle
    // ---------------------------------------------------------------
    @Override
    protected void onCreate(Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);
        loadSettings();
        buildUi();
        cameraManager = (CameraManager) getSystemService(CAMERA_SERVICE);
        sensorManager = (SensorManager) getSystemService(SENSOR_SERVICE);
        enumerateLenses();
        buildLensButtons();
        buildZoomButtons();
        buildDepthButtons();
        updateModeUi();
        updatePixelInfo();
        SharedPreferences prefs = getSharedPreferences("macrostack", MODE_PRIVATE);
        if (!prefs.getBoolean("v50HintShown", false)) {
            prefs.edit().putBoolean("v50HintShown", true).apply();
            uiHandler.postDelayed(() -> toast(
                    "v5.1：TIFF 巨图会同时生成相册可打开的可查看版；"
                            + "点顶部「镜头像素」选每个镜头的拍摄像素，"
                            + "设置里可开 TIFF16 巨图输出"), 900);
        }
        if (checkSelfPermission(Manifest.permission.CAMERA) != PackageManager.PERMISSION_GRANTED) {
            requestPermissions(new String[]{Manifest.permission.CAMERA}, REQ_CAMERA);
        }
    }

    @Override
    protected void onResume() {
        super.onResume();
        startCameraThread();
        Sensor accel = sensorManager.getDefaultSensor(Sensor.TYPE_ACCELEROMETER);
        if (accel != null) sensorManager.registerListener(this, accel, SensorManager.SENSOR_DELAY_UI);
        if (checkSelfPermission(Manifest.permission.CAMERA) == PackageManager.PERMISSION_GRANTED) {
            if (previewView.isAvailable()) openCamera();
            else previewView.setSurfaceTextureListener(surfaceListener);
        } else {
            setStatus("需要相机权限，请允许后重开 App");
        }
    }

    @Override
    protected void onPause() {
        saveSettings();
        sensorManager.unregisterListener(this);
        closeCamera();
        stopCameraThread();
        super.onPause();
    }

    @Override
    public void onRequestPermissionsResult(int requestCode, String[] permissions, int[] results) {
        super.onRequestPermissionsResult(requestCode, permissions, results);
        if (requestCode == REQ_CAMERA && results.length > 0
                && results[0] == PackageManager.PERMISSION_GRANTED) {
            if (previewView.isAvailable()) openCamera();
            else previewView.setSurfaceTextureListener(surfaceListener);
        }
    }

    @Override
    public boolean onKeyDown(int keyCode, KeyEvent event) {
        if ((keyCode == KeyEvent.KEYCODE_VOLUME_DOWN || keyCode == KeyEvent.KEYCODE_VOLUME_UP)
                && !busy && resultOverlay.getVisibility() != View.VISIBLE) {
            startStackCapture();
            return true;
        }
        return super.onKeyDown(keyCode, event);
    }

    @Override
    public void onSensorChanged(SensorEvent event) {
        double mag = Math.sqrt(event.values[0] * event.values[0]
                + event.values[1] * event.values[1] + event.values[2] * event.values[2]);
        accelEma = accelEma * 0.9 + mag * 0.1;
        shakeLevel = shakeLevel * 0.85 + Math.abs(mag - accelEma) * 0.15;
        long now = System.currentTimeMillis();
        if (levelText != null && now - lastLevelUiAt > 250) {
            lastLevelUiAt = now;
            double roll = Math.toDegrees(Math.atan2(event.values[0], event.values[1]));
            double pitch = Math.toDegrees(Math.atan2(event.values[2],
                    Math.hypot(event.values[0], event.values[1])));
            final double r = roll;
            final double pt = pitch;
            uiHandler.post(() -> {
                boolean flat = Math.abs(r) < 2.0;
                levelText.setText((flat ? "— 水平 ✓ —"
                        : String.format(Locale.US, "倾斜 %.0f°", Math.abs(r)))
                        + String.format(Locale.US, "  前后 %.0f°", pt));
                levelText.setTextColor(flat ? ORANGE : Color.rgb(255, 180, 60));
            });
        }
    }

    private void loadSettings() {
        SharedPreferences p = getSharedPreferences("macrostack", MODE_PRIVATE);
        depthIndex = p.getInt("depthIndex", 1);
        manualFrames = p.getInt("manualFrames", 0);
        outputLongEdge = p.getInt("outputLongEdge", 16384);
        captureHighest = p.getBoolean("captureHighest", true);
        peakingEnabled = p.getBoolean("peakingEnabled", true);
        steadyWait = p.getBoolean("steadyWait", true);
        startDelaySec = p.getInt("startDelaySec", 2);
        gridEnabled = p.getBoolean("gridEnabled", false);
        gridMode = p.getInt("gridMode", gridEnabled ? 1 : 0);
        peakingSensitivity = p.getInt("peakingSensitivity", 1);
        zebraEnabled = p.getBoolean("zebraEnabled", true);
        focusDistribution = p.getInt("focusDistribution", 0);
        histogramEnabled = p.getBoolean("histogramEnabled", true);
        exposureCompensation = p.getInt("exposureCompensation", 0);
        outputPng = p.getBoolean("outputPng", true);
        lowNoiseCapture = p.getBoolean("lowNoiseCapture", true);
        zoomRatio = p.getFloat("zoomRatio", 1f);
        outputFormat = p.getInt("outputFormat",
                outputPng ? Stacker.FORMAT_PNG : Stacker.FORMAT_JPEG);
        upscale2x = p.getBoolean("upscale2x", false);
        sharpenLevel = p.getInt("sharpenLevel", 1);
        peakingColor = p.getInt("peakingColor", 0);
        loupeZoom = p.getInt("loupeZoom", 3);
        autoFrames = p.getBoolean("autoFrames", false);
        jpegQuality100 = p.getBoolean("jpegQuality100", true);
        vibranceEnabled = p.getBoolean("vibranceEnabled", true);
        linearBlendEnabled = p.getBoolean("linearBlendEnabled", true);
        countdownBuzz = p.getBoolean("countdownBuzz", true);
        savedLensKey = p.getString("savedLensKey", "");
        String sizesPref = p.getString("selectedSizeByLens", "");
        if (sizesPref != null) {
            for (String part : sizesPref.split(";")) {
                int eq = part.indexOf('=');
                if (eq > 0) {
                    selectedSizeByLens.put(part.substring(0, eq),
                            part.substring(eq + 1));
                }
            }
        }
    }

    private void saveSettings() {
        getSharedPreferences("macrostack", MODE_PRIVATE).edit()
                .putInt("depthIndex", depthIndex)
                .putInt("manualFrames", manualFrames)
                .putInt("outputLongEdge", outputLongEdge)
                .putBoolean("captureHighest", captureHighest)
                .putBoolean("peakingEnabled", peakingEnabled)
                .putBoolean("steadyWait", steadyWait)
                .putInt("startDelaySec", startDelaySec)
                .putBoolean("gridEnabled", gridEnabled)
                .putInt("gridMode", gridMode)
                .putInt("peakingSensitivity", peakingSensitivity)
                .putBoolean("zebraEnabled", zebraEnabled)
                .putInt("focusDistribution", focusDistribution)
                .putBoolean("histogramEnabled", histogramEnabled)
                .putInt("exposureCompensation", exposureCompensation)
                .putBoolean("outputPng", outputPng)
                .putBoolean("lowNoiseCapture", lowNoiseCapture)
                .putFloat("zoomRatio", zoomRatio)
                .putInt("outputFormat", outputFormat)
                .putBoolean("upscale2x", upscale2x)
                .putInt("sharpenLevel", sharpenLevel)
                .putInt("peakingColor", peakingColor)
                .putInt("loupeZoom", loupeZoom)
                .putBoolean("autoFrames", autoFrames)
                .putBoolean("jpegQuality100", jpegQuality100)
                .putBoolean("vibranceEnabled", vibranceEnabled)
                .putBoolean("linearBlendEnabled", linearBlendEnabled)
                .putBoolean("countdownBuzz", countdownBuzz)
                .putString("savedLensKey",
                        currentLens != null ? currentLens.key() : savedLensKey)
                .putString("selectedSizeByLens", encodeSelectedSizes())
                .apply();
    }

    private String encodeSelectedSizes() {
        StringBuilder sb = new StringBuilder();
        for (Map.Entry<String, String> e : selectedSizeByLens.entrySet()) {
            if (sb.length() > 0) sb.append(';');
            sb.append(e.getKey()).append('=').append(e.getValue());
        }
        return sb.toString();
    }

    private void buzz(long ms) {
        try {
            Vibrator v = (Vibrator) getSystemService(VIBRATOR_SERVICE);
            if (v != null) {
                v.vibrate(VibrationEffect.createOneShot(ms,
                        VibrationEffect.DEFAULT_AMPLITUDE));
            }
        } catch (Exception ignored) {
        }
    }

    /** Magnifier loupe: enlarged crop around the tapped point. */
    private void showLoupe(float nx, float ny) {
        try {
            if (!previewView.isAvailable()) return;
            Bitmap bmp = previewView.getBitmap(480, 640);
            if (bmp == null) return;
            int side = Math.max(60, 480 / Math.max(2, loupeZoom));
            int x0 = clampInt(Math.round(nx * bmp.getWidth()) - side / 2,
                    0, bmp.getWidth() - side);
            int y0 = clampInt(Math.round(ny * bmp.getHeight()) - side / 2,
                    0, bmp.getHeight() - side);
            Bitmap crop = Bitmap.createBitmap(bmp, x0, y0, side, side);
            bmp.recycle();
            loupeImage.setImageBitmap(crop);
            loupeImage.setVisibility(View.VISIBLE);
            uiHandler.postDelayed(() -> loupeImage.setVisibility(View.GONE), 2600);
        } catch (Exception ignored) {
        }
    }

    @Override
    public void onAccuracyChanged(Sensor sensor, int accuracy) {
    }

    private boolean isSteady() {
        return shakeLevel < 0.22;
    }

    /** YUV analysis stream feeds peaking and/or zebra stripes. */
    private boolean overlayEnabled() {
        return peakingEnabled || zebraEnabled;
    }

    private int peakingThreshold() {
        return peakingSensitivity == 0 ? 85 : peakingSensitivity == 2 ? 32 : 55;
    }

    private final TextureView.SurfaceTextureListener surfaceListener =
            new TextureView.SurfaceTextureListener() {
                @Override
                public void onSurfaceTextureAvailable(SurfaceTexture surface, int w, int h) {
                    openCamera();
                }

                @Override
                public void onSurfaceTextureSizeChanged(SurfaceTexture surface, int w, int h) {
                    configureTransform(w, h);
                }

                @Override
                public boolean onSurfaceTextureDestroyed(SurfaceTexture surface) {
                    return true;
                }

                @Override
                public void onSurfaceTextureUpdated(SurfaceTexture surface) {
                }
            };

    // ---------------------------------------------------------------
    // UI
    // ---------------------------------------------------------------
    /** Mutually exclusive UI states. Capture shows shooting controls,
     *  stacking shows only progress, result shows only the result page.
     *  Panels are GONE (not just covered) outside capture state. */
    private void setUiState(int state) {
        uiState = state;
        uiHandler.post(() -> {
            boolean capture = state == UI_CAPTURE;
            if (topContainerView != null) {
                topContainerView.setVisibility(capture ? View.VISIBLE : View.GONE);
            }
            if (bottomPanelView != null) {
                bottomPanelView.setVisibility(capture ? View.VISIBLE : View.GONE);
            }
            if (histogramView != null) {
                histogramView.setVisibility(capture && histogramEnabled
                        ? View.VISIBLE : View.GONE);
            }
            if (levelText != null) {
                levelText.setVisibility(capture ? View.VISIBLE : View.GONE);
            }
            if (!capture && loupeImage != null) loupeImage.setVisibility(View.GONE);
            if (!capture && counterText != null) counterText.setText("");
            if (stackingOverlay != null) {
                stackingOverlay.setVisibility(state == UI_STACKING
                        ? View.VISIBLE : View.GONE);
            }
            if (resultOverlay != null) {
                resultOverlay.setVisibility(state == UI_RESULT
                        ? View.VISIBLE : View.GONE);
            }
        });
    }

    private void buildUi() {
        FrameLayout root = new FrameLayout(this);
        root.setBackgroundColor(Color.BLACK);
        // Respect status/navigation bar insets (Android 15 edge-to-edge
        // would otherwise draw our top panel under the system bars).
        root.setFitsSystemWindows(true);

        previewView = new TextureView(this);
        previewView.setLayoutParams(new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        previewView.setSurfaceTextureListener(surfaceListener);
        previewView.setOnTouchListener((v, event) -> {
            float nx = event.getX() / v.getWidth();
            float ny = event.getY() / v.getHeight();
            // Two-finger pinch zoom (clamped to the lens zoom range).
            if (event.getPointerCount() == 2 && !busy) {
                float dx = event.getX(0) - event.getX(1);
                float dy = event.getY(0) - event.getY(1);
                float dist = (float) Math.hypot(dx, dy);
                if (event.getActionMasked() == MotionEvent.ACTION_POINTER_DOWN) {
                    lastPinchDist = dist;
                } else if (event.getActionMasked() == MotionEvent.ACTION_MOVE
                        && lastPinchDist > 0 && currentLens != null
                        && currentLens.zoomRange != null) {
                    float lo = currentLens.zoomRange.getLower();
                    float hi = currentLens.zoomRange.getUpper();
                    zoomRatio = Math.max(lo, Math.min(hi,
                            zoomRatio * dist / lastPinchDist));
                    lastPinchDist = dist;
                    long nowMs = System.currentTimeMillis();
                    if (nowMs - lastZoomUiAt > 200) {
                        lastZoomUiAt = nowMs;
                        buildZoomButtons();
                    }
                    updatePreview();
                }
                return true;
            }
            if (event.getActionMasked() == MotionEvent.ACTION_POINTER_UP) {
                lastPinchDist = 0f;
                return true;
            }
            if (drawBoxMode && !busy) {
                switch (event.getAction()) {
                    case MotionEvent.ACTION_DOWN:
                        dragStartX = nx;
                        dragStartY = ny;
                        subjectBoxView.show(nx, ny, nx, ny);
                        break;
                    case MotionEvent.ACTION_MOVE:
                        subjectBoxView.show(Math.min(dragStartX, nx), Math.min(dragStartY, ny),
                                Math.max(dragStartX, nx), Math.max(dragStartY, ny));
                        break;
                    case MotionEvent.ACTION_UP:
                        drawBoxMode = false;
                        styleChip(manualBoxButton, false);
                        float l = Math.min(dragStartX, nx), t = Math.min(dragStartY, ny);
                        float r = Math.max(dragStartX, nx), b = Math.max(dragStartY, ny);
                        if (r - l > 0.06f && b - t > 0.06f) {
                            setSubjectBox(l, t, r, b);
                        } else {
                            subjectBoxView.hideBox();
                            setStatus("框太小了，拖一个大一点的框包住主体");
                        }
                        break;
                }
                return true;
            }
            if (event.getAction() == MotionEvent.ACTION_UP && !busy) {
                long nowTap = System.currentTimeMillis();
                if (nowTap - lastTapAt < 350) {
                    // Double tap: back to 1x, handy after auto-zoom framing.
                    lastTapAt = 0;
                    zoomRatio = 1f;
                    buildZoomButtons();
                    updatePixelInfo();
                    updatePreview();
                    setStatus("已回到 1.0×（双击画面可快速复位变焦）");
                    return true;
                }
                lastTapAt = nowTap;
                onTapSubject(nx, ny);
                showLoupe(nx, ny);
            }
            return true;
        });
        root.addView(previewView);

        peakingView = new ImageView(this);
        peakingView.setLayoutParams(new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        peakingView.setScaleType(ImageView.ScaleType.FIT_XY);
        root.addView(peakingView);

        gridView = new View(this) {
            private final Paint gridPaint = new Paint();
            {
                gridPaint.setColor(Color.argb(90, 255, 255, 255));
                gridPaint.setStrokeWidth(1.5f);
            }
            @Override
            protected void onDraw(Canvas canvas) {
                int w = getWidth();
                int h = getHeight();
                float gx1 = gridMode == 3 ? w * 0.382f : w / 3f;
                float gx2 = gridMode == 3 ? w * 0.618f : 2 * w / 3f;
                float gy1 = gridMode == 3 ? h * 0.382f : h / 3f;
                float gy2 = gridMode == 3 ? h * 0.618f : 2 * h / 3f;
                canvas.drawLine(gx1, 0, gx1, h, gridPaint);
                canvas.drawLine(gx2, 0, gx2, h, gridPaint);
                canvas.drawLine(0, gy1, w, gy1, gridPaint);
                canvas.drawLine(0, gy2, w, gy2, gridPaint);
                if (gridMode == 2) {
                    Paint center = new Paint();
                    center.setColor(Color.argb(150, 46, 230, 107));
                    center.setStrokeWidth(2f);
                    canvas.drawLine(w / 2f, 0, w / 2f, h, center);
                    canvas.drawLine(0, h / 2f, w, h / 2f, center);
                    canvas.drawCircle(w / 2f, h / 2f, dp(26), center);
                }
            }
        };
        gridView.setLayoutParams(new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        gridView.setVisibility(gridMode > 0 ? View.VISIBLE : View.GONE);
        root.addView(gridView);

        reticleView = new ReticleView(this);
        reticleView.setLayoutParams(new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        root.addView(reticleView);

        subjectBoxView = new SubjectBoxView(this);
        subjectBoxView.setLayoutParams(new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));
        root.addView(subjectBoxView);

        histogramView = new HistogramView(this);
        histogramView.setBackground(rounded(Color.argb(150, 10, 12, 14), dp(10)));
        histogramView.setVisibility(histogramEnabled ? View.VISIBLE : View.GONE);
        histogramView.setOnClickListener(v -> {
            histogramEnabled = false;
            histogramView.setVisibility(View.GONE);
            setStatus("直方图已隐藏，可在设置里重新打开");
        });
        FrameLayout.LayoutParams histParams = new FrameLayout.LayoutParams(dp(116), dp(58));
        histParams.gravity = Gravity.CENTER_VERTICAL | Gravity.LEFT;
        histParams.leftMargin = dp(10);
        root.addView(histogramView, histParams);

        levelText = text("— 水平 —", 13, ORANGE);
        levelText.setGravity(Gravity.CENTER);
        levelText.setShadowLayer(6, 0, 1, Color.BLACK);
        FrameLayout.LayoutParams levelParams = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        levelParams.gravity = Gravity.TOP | Gravity.CENTER_HORIZONTAL;
        levelParams.topMargin = dp(184);
        root.addView(levelText, levelParams);

        loupeImage = new ImageView(this);
        loupeImage.setScaleType(ImageView.ScaleType.FIT_XY);
        loupeImage.setBackground(rounded(Color.BLACK, dp(14)));
        loupeImage.setPadding(dp(3), dp(3), dp(3), dp(3));
        loupeImage.setVisibility(View.GONE);
        FrameLayout.LayoutParams loupeParams = new FrameLayout.LayoutParams(dp(150), dp(150));
        loupeParams.gravity = Gravity.CENTER_VERTICAL | Gravity.RIGHT;
        loupeParams.rightMargin = dp(10);
        root.addView(loupeImage, loupeParams);

        // Top container: title row + lens row + zoom row stacked in one
        // panel so nothing can overlap or be pushed off-screen.
        LinearLayout topContainer = new LinearLayout(this);
        topContainerView = topContainer;
        topContainer.setOrientation(LinearLayout.VERTICAL);
        topContainer.setBackground(glassBackground(dp(24)));
        topContainer.setElevation(dp(10));
        topContainer.setPadding(dp(12), dp(8), dp(12), dp(8));

        LinearLayout topBar = new LinearLayout(this);
        topBar.setOrientation(LinearLayout.HORIZONTAL);
        topBar.setGravity(Gravity.CENTER_VERTICAL);
        TextView title = text("微距堆栈 v5.1", 14, Color.WHITE);
        title.setSingleLine(true);
        title.setTypeface(android.graphics.Typeface.DEFAULT_BOLD);
        topBar.addView(title);
        View spacer = new View(this);
        topBar.addView(spacer, new LinearLayout.LayoutParams(0, 1, 1f));
        torchButton = chipButton("补光");
        torchButton.setOnClickListener(v -> {
            torchOn = !torchOn;
            styleChip(torchButton, torchOn);
            updatePreview();
        });
        topBar.addView(torchButton);
        Button detectBtn = chipButton("识别主体");
        detectBtn.setOnClickListener(v -> autoDetectSubject());
        topBar.addView(detectBtn);
        Button settingsBtn = chipButton("⚙ 设置");
        settingsBtn.setContentDescription("打开设置");
        styleChip(settingsBtn, true);
        settingsBtn.setOnClickListener(v -> showSettings());
        topBar.addView(settingsBtn);
        topContainer.addView(topBar);

        HorizontalScrollView lensScroll = new HorizontalScrollView(this);
        lensScroll.setHorizontalScrollBarEnabled(false);
        lensScroll.setPadding(0, dp(6), 0, 0);
        lensRow = new LinearLayout(this);
        lensRow.setOrientation(LinearLayout.HORIZONTAL);
        lensScroll.addView(lensRow);
        topContainer.addView(lensScroll);

        zoomRow = new LinearLayout(this);
        zoomRow.setOrientation(LinearLayout.HORIZONTAL);
        zoomRow.setPadding(0, dp(4), 0, 0);
        topContainer.addView(zoomRow);

        // Always-visible pixel truth line: current lens, chosen size,
        // and the actual size of the last captured frame.
        LinearLayout pixelRow = new LinearLayout(this);
        pixelRow.setOrientation(LinearLayout.HORIZONTAL);
        pixelRow.setGravity(Gravity.CENTER_VERTICAL);
        pixelRow.setPadding(0, dp(5), 0, 0);
        pixelInfoText = text("镜头像素读取中…", 11, Color.WHITE);
        pixelInfoText.setLineSpacing(0, 1.15f);
        pixelRow.addView(pixelInfoText, weightParams());
        Button pixelBtn = chipButton("镜头像素");
        pixelBtn.setContentDescription("选择镜头和拍摄像素");
        styleChip(pixelBtn, true);
        pixelBtn.setOnClickListener(v -> showLensPixelPicker());
        pixelRow.addView(pixelBtn);
        topContainer.addView(pixelRow);

        FrameLayout.LayoutParams topParams = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        topParams.gravity = Gravity.TOP;
        topParams.leftMargin = dp(10);
        topParams.rightMargin = dp(10);
        topParams.topMargin = dp(10);
        root.addView(topContainer, topParams);

        // Big capture counter
        counterText = text("", 44, Color.WHITE);
        counterText.setTypeface(android.graphics.Typeface.DEFAULT_BOLD);
        counterText.setGravity(Gravity.CENTER);
        counterText.setShadowLayer(8, 0, 2, Color.BLACK);
        FrameLayout.LayoutParams counterParams = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        counterParams.gravity = Gravity.CENTER;
        root.addView(counterText, counterParams);

        // Bottom panel
        LinearLayout panel = new LinearLayout(this);
        bottomPanelView = panel;
        panel.setOrientation(LinearLayout.VERTICAL);
        panel.setBackground(glassBackground(dp(26)));
        panel.setElevation(dp(12));
        panel.setPadding(dp(14), dp(9), dp(14), dp(10));

        paramsText = text("ISO --   SS --   EV 0.0   MF --", 12, TEXT_DIM);
        paramsText.setGravity(Gravity.CENTER);
        paramsText.setTypeface(android.graphics.Typeface.MONOSPACE);
        panel.addView(paramsText);

        LinearLayout boxRow = new LinearLayout(this);
        boxRow.setOrientation(LinearLayout.HORIZONTAL);
        boxRow.setPadding(0, dp(5), 0, 0);
        Button autoBoxBtn = chipButton("🎯 自动框选");
        autoBoxBtn.setOnClickListener(v -> autoDetectSubject());
        boxRow.addView(autoBoxBtn, weightParams());
        manualBoxButton = chipButton("✋ 手动框选");
        manualBoxButton.setOnClickListener(v -> {
            drawBoxMode = !drawBoxMode;
            styleChip(manualBoxButton, drawBoxMode);
            setStatus(drawBoxMode ? "在画面上拖动，框住昆虫或物体主体" : "已取消手动框选");
        });
        boxRow.addView(manualBoxButton, weightParams());
        Button clearBoxBtn = chipButton("清除框选");
        clearBoxBtn.setOnClickListener(v -> {
            subjectRect = null;
            trackTemplate = null;
            subjectBoxView.hideBox();
            setStatus("已清除主体框选，将全画面堆栈");
        });
        boxRow.addView(clearBoxBtn, weightParams());
        panel.addView(boxRow);

        filmstripScroll = new HorizontalScrollView(this);
        filmstripScroll.setHorizontalScrollBarEnabled(false);
        filmstripScroll.setVisibility(View.GONE);
        filmstripRow = new LinearLayout(this);
        filmstripRow.setOrientation(LinearLayout.HORIZONTAL);
        filmstripRow.setPadding(0, dp(8), 0, dp(4));
        filmstripScroll.addView(filmstripRow);
        panel.addView(filmstripScroll);

        statusPill = text("点一下主体，或点「识别主体」", 14, Color.WHITE);
        statusPill.setGravity(Gravity.CENTER);
        panel.addView(statusPill);

        progressBar = new ProgressBar(this, null, android.R.attr.progressBarStyleHorizontal);
        progressBar.setMax(100);
        progressBar.setVisibility(View.GONE);
        LinearLayout.LayoutParams progParams = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(8));
        progParams.topMargin = dp(8);
        panel.addView(progressBar, progParams);

        // Mode segmented
        LinearLayout modeRow = new LinearLayout(this);
        modeRow.setOrientation(LinearLayout.HORIZONTAL);
        modeRow.setPadding(0, dp(7), 0, 0);
        autoModeBtn = segmentedButton("自动堆栈");
        autoModeBtn.setOnClickListener(v -> {
            preciseMode = false;
            afState = subjectLocked ? AfState.TAP : AfState.CONTINUOUS;
            updateModeUi();
            updatePreview();
        });
        preciseModeBtn = segmentedButton("精细范围 A/B");
        preciseModeBtn.setOnClickListener(v -> {
            preciseMode = true;
            afState = AfState.MANUAL;
            updateModeUi();
            updatePreview();
        });
        modeRow.addView(autoModeBtn, weightParams());
        modeRow.addView(preciseModeBtn, weightParams());
        panel.addView(modeRow);

        // Depth chips (auto mode)
        depthRow = new LinearLayout(this);
        depthRow.setOrientation(LinearLayout.HORIZONTAL);
        depthRow.setPadding(0, dp(6), 0, 0);
        panel.addView(depthRow);

        // Quality segmented: Fast / Balanced / Precise (like reference app)
        LinearLayout qualityRow = new LinearLayout(this);
        qualityRow.setOrientation(LinearLayout.HORIZONTAL);
        qualityRow.setPadding(0, dp(5), 0, 0);
        String[] qualityLabels = {"快速", "均衡", "精细·原尺寸"};
        int[] qualityEdges = {3072, 4096, 16384};
        List<Button> qualityButtons = new ArrayList<>();
        for (int i = 0; i < qualityLabels.length; i++) {
            Button b = chipButton(qualityLabels[i]);
            b.setTextSize(11);
            final int edge = qualityEdges[i];
            final int idx = i;
            b.setOnClickListener(v -> {
                outputLongEdge = edge;
                for (int j = 0; j < qualityButtons.size(); j++) {
                    styleChip(qualityButtons.get(j), j == idx);
                }
            });
            styleChip(b, i == 2 ? outputLongEdge >= 8192
                    : qualityEdges[i] == outputLongEdge);
            qualityButtons.add(b);
            qualityRow.addView(b, weightParams());
        }
        panel.addView(qualityRow);

        // Precise panel
        precisePanel = new LinearLayout(this);
        precisePanel.setOrientation(LinearLayout.VERTICAL);
        precisePanel.setPadding(0, dp(10), 0, 0);
        rangeSlider = new RangeSliderView(this);
        rangeSlider.setLayoutParams(new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(52)));
        precisePanel.addView(rangeSlider);
        focusLabel = text("", 13, Color.WHITE);
        precisePanel.addView(focusLabel);
        focusBar = new SeekBar(this);
        focusBar.setMax(1000);
        focusBar.setOnSeekBarChangeListener(new SeekBar.OnSeekBarChangeListener() {
            @Override
            public void onProgressChanged(SeekBar bar, int progress, boolean fromUser) {
                if (maxDiopters > 0) {
                    manualFocusDiopters = maxDiopters * progress / 1000f;
                    updateFocusLabel();
                    if (fromUser && !busy) updatePreview();
                }
            }

            @Override public void onStartTrackingTouch(SeekBar bar) {}
            @Override public void onStopTrackingTouch(SeekBar bar) {}
        });
        precisePanel.addView(focusBar);
        LinearLayout abRow = new LinearLayout(this);
        abRow.setOrientation(LinearLayout.HORIZONTAL);
        Button nearBtn = chipButton("设 A · 最近点");
        nearBtn.setOnClickListener(v -> {
            nearDiopters = manualFocusDiopters;
            updateRangeLabel();
        });
        Button farBtn = chipButton("设 B · 最远点");
        farBtn.setOnClickListener(v -> {
            farDiopters = manualFocusDiopters;
            updateRangeLabel();
        });
        abRow.addView(nearBtn, weightParams());
        abRow.addView(farBtn, weightParams());
        precisePanel.addView(abRow);
        rangeLabel = text("", 13, Color.rgb(255, 210, 120));
        rangeLabel.setPadding(0, dp(6), 0, 0);
        precisePanel.addView(rangeLabel);
        panel.addView(precisePanel);

        // Shutter row
        LinearLayout shutterRow = new LinearLayout(this);
        shutterRow.setOrientation(LinearLayout.HORIZONTAL);
        shutterRow.setGravity(Gravity.CENTER_VERTICAL);
        shutterRow.setPadding(0, dp(7), 0, 0);
        Button importBtn = chipButton("导入合成");
        importBtn.setOnClickListener(v -> pickImport());
        shutterRow.addView(importBtn, weightParams());

        shutterButton = new Button(this);
        shutterButton.setText("堆栈");
        shutterButton.setTextSize(17);
        shutterButton.setTextColor(Color.BLACK);
        shutterButton.setTypeface(android.graphics.Typeface.DEFAULT_BOLD);
        GradientDrawable shutterBg = new GradientDrawable();
        shutterBg.setShape(GradientDrawable.OVAL);
        shutterBg.setColor(Color.WHITE);
        shutterBg.setStroke(dp(5), ORANGE);
        shutterButton.setElevation(dp(8));
        shutterButton.setContentDescription("开始堆栈拍摄");
        shutterButton.setBackground(shutterBg);
        LinearLayout.LayoutParams shutterParams = new LinearLayout.LayoutParams(dp(76), dp(76));
        shutterParams.leftMargin = dp(18);
        shutterParams.rightMargin = dp(18);
        shutterButton.setLayoutParams(shutterParams);
        shutterButton.setOnClickListener(v -> startStackCapture());
        shutterRow.addView(shutterButton);

        peakingButton = chipButton("👁 峰值");
        styleChip(peakingButton, peakingEnabled);
        peakingButton.setOnClickListener(v -> {
            peakingEnabled = !peakingEnabled;
            styleChip(peakingButton, peakingEnabled);
            if (!overlayEnabled()) peakingView.setImageBitmap(null);
            reopenCamera();
        });
        shutterRow.addView(peakingButton, weightParams());
        panel.addView(shutterRow);

        FrameLayout.LayoutParams panelParams = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        panelParams.gravity = Gravity.BOTTOM;
        panelParams.leftMargin = dp(10);
        panelParams.rightMargin = dp(10);
        panelParams.bottomMargin = dp(10);
        root.addView(panel, panelParams);

        // Stacking overlay with live sharp-region heatmap
        stackingOverlay = new FrameLayout(this);
        stackingOverlay.setBackgroundColor(Color.argb(210, 10, 12, 14));
        stackingOverlay.setVisibility(View.GONE);
        // Elevation decides z-order over the glass panels (dp10/12);
        // without this the panels floated above the overlays in v5.0.
        stackingOverlay.setElevation(dp(30));
        stackingOverlay.setClickable(true);
        stackingBackdrop = new ImageView(this);
        stackingBackdrop.setScaleType(ImageView.ScaleType.CENTER_CROP);
        stackingBackdrop.setAlpha(0.55f);
        stackingOverlay.addView(stackingBackdrop, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT));
        LinearLayout stackBox = new LinearLayout(this);
        stackBox.setOrientation(LinearLayout.VERTICAL);
        stackBox.setBackground(glassBackground(dp(28)));
        stackBox.setElevation(dp(14));
        stackBox.setPadding(dp(18), dp(16), dp(18), dp(18));
        TextView stackTitle = text("焦点合成", 18, Color.WHITE);
        stackTitle.setTypeface(android.graphics.Typeface.DEFAULT_BOLD);
        stackTitle.setGravity(Gravity.CENTER);
        stackBox.addView(stackTitle);
        TextView stackHint = text("热力图：颜色代表每个区域由哪一张照片提供最清晰细节",
                12, Color.rgb(170, 180, 190));
        stackHint.setGravity(Gravity.CENTER);
        stackHint.setPadding(0, dp(6), 0, dp(10));
        stackBox.addView(stackHint);
        heatmapImage = new ImageView(this);
        heatmapImage.setScaleType(ImageView.ScaleType.FIT_CENTER);
        heatmapImage.setAdjustViewBounds(true);
        stackBox.addView(heatmapImage);
        stackingProgress = new ProgressBar(this, null,
                android.R.attr.progressBarStyleHorizontal);
        stackingProgress.setMax(100);
        LinearLayout.LayoutParams spParams = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, dp(8));
        spParams.topMargin = dp(12);
        stackBox.addView(stackingProgress, spParams);
        LinearLayout stackBtnRow = new LinearLayout(this);
        stackBtnRow.setOrientation(LinearLayout.HORIZONTAL);
        stackBtnRow.setPadding(0, dp(12), 0, 0);
        stackingText = text("准备合成…", 13, Color.WHITE);
        stackBtnRow.addView(stackingText, weightParams());
        Button cancelBtn = chipButton("✕ 取消");
        cancelBtn.setOnClickListener(v -> cancelMerge = true);
        stackBtnRow.addView(cancelBtn);
        stackBox.addView(stackBtnRow);
        FrameLayout.LayoutParams stackBoxParams = new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT);
        stackBoxParams.gravity = Gravity.CENTER;
        stackBoxParams.leftMargin = dp(16);
        stackBoxParams.rightMargin = dp(16);
        stackingOverlay.addView(stackBox, stackBoxParams);
        root.addView(stackingOverlay, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        // Result overlay
        resultOverlay = new FrameLayout(this);
        resultOverlay.setBackgroundColor(Color.argb(235, 8, 10, 12));
        resultOverlay.setVisibility(View.GONE);
        resultOverlay.setElevation(dp(32));
        resultOverlay.setClickable(true);
        resultBackdrop = new ImageView(this);
        resultBackdrop.setScaleType(ImageView.ScaleType.CENTER_CROP);
        resultBackdrop.setAlpha(0.5f);
        resultOverlay.addView(resultBackdrop, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT));
        // Column layout: preview takes the space above the info bar,
        // the bar sits below it. They can never overlap, however long
        // the result text gets (v5.0 used fixed bottom margins).
        LinearLayout resultColumn = new LinearLayout(this);
        resultColumn.setOrientation(LinearLayout.VERTICAL);
        FrameLayout resultImageFrame = new FrameLayout(this);
        resultImage = new ImageView(this);
        resultImage.setScaleType(ImageView.ScaleType.FIT_CENTER);
        resultImageFrame.addView(resultImage, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT));
        resultSingleImage = new ImageView(this);
        resultSingleImage.setScaleType(ImageView.ScaleType.FIT_CENTER);
        resultSingleImage.setVisibility(View.GONE);
        resultImageFrame.addView(resultSingleImage, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT));
        resultColumn.addView(resultImageFrame, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, 0, 1f));
        LinearLayout resultBar = new LinearLayout(this);
        resultBar.setOrientation(LinearLayout.VERTICAL);
        resultBar.setBackground(glassBackground(dp(26)));
        resultBar.setElevation(dp(12));
        resultBar.setPadding(dp(14), dp(10), dp(14), dp(12));
        resultInfo = text("", 13, Color.WHITE);
        resultInfo.setGravity(Gravity.CENTER);
        resultInfo.setLineSpacing(0, 1.15f);
        ScrollView resultInfoScroll = new ScrollView(this);
        resultInfoScroll.setVerticalScrollBarEnabled(false);
        resultInfoScroll.addView(resultInfo);
        resultBar.addView(resultInfoScroll, new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.WRAP_CONTENT) {{
            height = dp(104);
        }});
        LinearLayout resultBtns = new LinearLayout(this);
        resultBtns.setOrientation(LinearLayout.HORIZONTAL);
        resultBtns.setPadding(0, dp(8), 0, 0);
        Button compareBtn = chipButton("按住单张");
        compareBtn.setOnTouchListener((v, event) -> {
            if (event.getAction() == MotionEvent.ACTION_DOWN && lastSingleFile != null) {
                BitmapFactory.Options o = new BitmapFactory.Options();
                o.inSampleSize = 2;
                Bitmap b = BitmapFactory.decodeFile(lastSingleFile.getAbsolutePath(), o);
                if (b != null) resultImage.setImageBitmap(b);
                resultInfo.setText("单张原片（松开回到堆栈图）");
            } else if (event.getAction() == MotionEvent.ACTION_UP
                    || event.getAction() == MotionEvent.ACTION_CANCEL) {
                File showFile = lastViewFile != null ? lastViewFile : lastMergedFile;
                Bitmap b = decodePreview(showFile);
                if (b != null) resultImage.setImageBitmap(b);
                resultInfo.setText(resultInfoFull);
            }
            return true;
        });
        resultBtns.addView(compareBtn, weightParams());
        Button flickerBtn = chipButton("闪烁");
        flickerBtn.setOnClickListener(v -> toggleFlicker(flickerBtn));
        resultBtns.addView(flickerBtn, weightParams());
        Button shareBtn = chipButton("分享");
        shareBtn.setContentDescription("分享可查看版");
        shareBtn.setOnClickListener(v -> shareResult(false));
        shareGiantBtn = chipButton("分享巨图");
        shareGiantBtn.setContentDescription("分享 TIFF16 巨图");
        shareGiantBtn.setOnClickListener(v -> shareResult(true));
        Button doneBtn = chipButton("完成");
        doneBtn.setOnClickListener(v -> {
            flickerOn = false;
            setUiState(UI_CAPTURE);
        });
        resultBtns.addView(shareBtn, weightParams());
        resultBtns.addView(shareGiantBtn, weightParams());
        resultBtns.addView(doneBtn, weightParams());
        resultBar.addView(resultBtns);
        // Split compare slider: drag to reveal single frame on the left,
        // stacked result on the right (Sharp-style split compare).
        LinearLayout compareRow = new LinearLayout(this);
        compareRow.setOrientation(LinearLayout.HORIZONTAL);
        compareRow.setGravity(Gravity.CENTER_VERTICAL);
        compareRow.setPadding(0, dp(8), 0, 0);
        TextView compareLabel = text("单张 | 堆栈", 12, Color.rgb(170, 180, 190));
        compareRow.addView(compareLabel);
        compareSlider = new SeekBar(this);
        compareSlider.setMax(100);
        compareSlider.setProgress(0);
        compareSlider.setOnSeekBarChangeListener(new SeekBar.OnSeekBarChangeListener() {
            @Override
            public void onProgressChanged(SeekBar bar, int progress, boolean fromUser) {
                applyCompareSplit(progress);
            }
            @Override public void onStartTrackingTouch(SeekBar bar) {}
            @Override public void onStopTrackingTouch(SeekBar bar) {}
        });
        compareRow.addView(compareSlider, weightParams());
        Button deleteOriginalsBtn = chipButton("删原片");
        deleteOriginalsBtn.setOnClickListener(v -> deleteOriginalFrames());
        compareRow.addView(deleteOriginalsBtn);
        resultBar.addView(compareRow);
        LinearLayout.LayoutParams rbParams = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.WRAP_CONTENT);
        rbParams.leftMargin = dp(10);
        rbParams.rightMargin = dp(10);
        rbParams.bottomMargin = dp(10);
        resultColumn.addView(resultBar, rbParams);
        resultOverlay.addView(resultColumn, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT));
        // Pinch to inspect the result at 100%+; double-tap resets.
        resultImage.setOnTouchListener((v, event) -> {
            if (event.getPointerCount() == 2) {
                float dx = event.getX(0) - event.getX(1);
                float dy = event.getY(0) - event.getY(1);
                float dist = (float) Math.hypot(dx, dy);
                if (event.getActionMasked() == MotionEvent.ACTION_POINTER_DOWN) {
                    lastResultPinch = dist;
                } else if (event.getActionMasked() == MotionEvent.ACTION_MOVE
                        && lastResultPinch > 0) {
                    resultScale = Math.max(1f, Math.min(6f,
                            resultScale * dist / lastResultPinch));
                    lastResultPinch = dist;
                    resultImage.setScaleX(resultScale);
                    resultImage.setScaleY(resultScale);
                }
                return true;
            }
            if (event.getAction() == MotionEvent.ACTION_UP) {
                long nowTap = System.currentTimeMillis();
                if (nowTap - lastTapAt < 350) {
                    resultScale = 1f;
                    resultImage.setScaleX(1f);
                    resultImage.setScaleY(1f);
                    lastTapAt = 0;
                } else {
                    lastTapAt = nowTap;
                }
            }
            return true;
        });
        root.addView(resultOverlay, new FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT, ViewGroup.LayoutParams.MATCH_PARENT));

        setContentView(root);
        // Gentle entrance: glass panels fade/slide in.
        topContainerView.setAlpha(0f);
        topContainerView.setTranslationY(-dp(24));
        topContainerView.animate().alpha(1f).translationY(0f)
                .setDuration(450).start();
        bottomPanelView.setAlpha(0f);
        bottomPanelView.setTranslationY(dp(36));
        bottomPanelView.animate().alpha(1f).translationY(0f)
                .setDuration(520).start();
        uiHandler.postDelayed(trackingLoop, 1200);
    }

    private int dp(int value) {
        return Math.round(value * getResources().getDisplayMetrics().density);
    }

    private TextView text(String s, int sp, int color) {
        TextView tv = new TextView(this);
        tv.setText(s);
        tv.setTextSize(sp);
        tv.setTextColor(color);
        return tv;
    }

    private GradientDrawable rounded(int color, int radius) {
        GradientDrawable d = new GradientDrawable();
        d.setColor(color);
        d.setCornerRadius(radius);
        return d;
    }

    /** Frosted-glass panel: translucent vertical gradient (lighter at the
     *  top edge, like light catching glass), hairline border, big radius.
     *  Combined with elevation shadow the preview glows through dimmed.
     *  (True backdrop blur is not available to plain Views; the stacking
     *  and result overlays use a blurred preview snapshot instead.) */
    private GradientDrawable glassBackground(int radius) {
        GradientDrawable d = new GradientDrawable(
                GradientDrawable.Orientation.TOP_BOTTOM,
                new int[]{Color.argb(185, 44, 54, 66),
                        Color.argb(165, 16, 20, 26)});
        d.setCornerRadius(radius);
        d.setStroke(Math.max(1, dp(1)), GLASS_STROKE);
        return d;
    }

    private GradientDrawable glassChip(boolean active) {
        GradientDrawable d;
        if (active) {
            d = new GradientDrawable(GradientDrawable.Orientation.TOP_BOTTOM,
                    new int[]{Color.rgb(92, 240, 140), Color.rgb(34, 196, 96)});
        } else {
            d = new GradientDrawable(GradientDrawable.Orientation.TOP_BOTTOM,
                    new int[]{Color.argb(140, 78, 90, 106),
                            Color.argb(115, 40, 48, 58)});
        }
        d.setCornerRadius(dp(19));
        d.setStroke(Math.max(1, dp(1)),
                active ? Color.argb(160, 220, 255, 230) : GLASS_STROKE);
        return d;
    }

    /** Blurred preview snapshot used as a frosted backdrop behind the
     *  stacking/result overlays. Downscale+upscale is a cheap gaussian;
     *  on API 31+ a real RenderEffect blur is applied to the snapshot
     *  image itself (never to a panel containing text). */
    private Bitmap blurredPreviewBackdrop() {
        try {
            if (!previewView.isAvailable()) return null;
            Bitmap frame = previewView.getBitmap(360, 640);
            if (frame == null) return null;
            Bitmap small = Bitmap.createScaledBitmap(frame, 45, 80, true);
            frame.recycle();
            Bitmap blurred = Bitmap.createScaledBitmap(small, 360, 640, true);
            small.recycle();
            return blurred;
        } catch (Exception e) {
            return null;
        }
    }

    private void applyBackdropBlur(ImageView target) {
        Bitmap backdrop = blurredPreviewBackdrop();
        if (backdrop != null) {
            target.setImageBitmap(backdrop);
            if (Build.VERSION.SDK_INT >= 31) {
                target.setRenderEffect(RenderEffect.createBlurEffect(
                        28f, 28f, Shader.TileMode.CLAMP));
            }
        }
    }

    private Button chipButton(String s) {
        Button b = new Button(this);
        b.setText(s);
        b.setAllCaps(false);
        b.setMinWidth(0);
        b.setMinimumWidth(0);
        b.setMinHeight(0);
        b.setMinimumHeight(0);
        b.setSingleLine(true);
        b.setTextSize(12);
        b.setTextColor(Color.WHITE);
        b.setBackground(glassChip(false));
        b.setElevation(dp(2));
        LinearLayout.LayoutParams p = new LinearLayout.LayoutParams(
                ViewGroup.LayoutParams.WRAP_CONTENT, dp(34));
        p.leftMargin = dp(3);
        p.rightMargin = dp(3);
        b.setLayoutParams(p);
        b.setPadding(dp(8), 0, dp(8), 0);
        return b;
    }

    private void styleChip(Button b, boolean active) {
        b.setBackground(glassChip(active));
        b.setTextColor(active ? Color.rgb(6, 40, 20) : Color.WHITE);
        b.setTypeface(active ? android.graphics.Typeface.DEFAULT_BOLD
                : android.graphics.Typeface.DEFAULT);
    }

    private Button segmentedButton(String s) {
        Button b = chipButton(s);
        b.setTextSize(14);
        return b;
    }

    private LinearLayout.LayoutParams weightParams() {
        LinearLayout.LayoutParams p = new LinearLayout.LayoutParams(
                0, ViewGroup.LayoutParams.WRAP_CONTENT, 1f);
        p.leftMargin = dp(3);
        p.rightMargin = dp(3);
        return p;
    }

    private void setStatus(String s) {
        uiHandler.post(() -> statusPill.setText(s));
    }

    private void setProgress(String msg, int percent) {
        uiHandler.post(() -> {
            progressBar.setVisibility(View.VISIBLE);
            progressBar.setProgress(percent);
            statusPill.setText(msg);
        });
    }

    private void hideProgress() {
        uiHandler.post(() -> {
            progressBar.setVisibility(View.GONE);
            counterText.setText("");
        });
    }

    private String diopterLabel(float d) {
        if (d <= 0.01f) return "无穷远";
        float cm = 100f / d;
        if (cm >= 200f) return String.format(Locale.US, "约%.1f米", cm / 100f);
        return String.format(Locale.US, "约%.0fcm", cm);
    }

    private void updateFocusLabel() {
        focusLabel.setText("手动对焦：" + diopterLabel(manualFocusDiopters)
                + String.format(Locale.US, "（%.2f D）", manualFocusDiopters));
    }

    private void updateRangeLabel() {
        if (rangeSlider != null) rangeSlider.invalidate();
        rangeLabel.setText("范围 A " + diopterLabel(nearDiopters)
                + " → B " + diopterLabel(farDiopters)
                + " · " + frameCount() + " 张");
    }

    private int frameCount() {
        return manualFrames > 0 ? manualFrames : DEPTH_FRAMES[depthIndex];
    }

    private void updateModeUi() {
        styleChip(autoModeBtn, !preciseMode);
        styleChip(preciseModeBtn, preciseMode);
        depthRow.setVisibility(preciseMode ? View.GONE : View.VISIBLE);
        precisePanel.setVisibility(preciseMode ? View.VISIBLE : View.GONE);
        if (preciseMode) {
            updateFocusLabel();
            updateRangeLabel();
            setStatus("拖滑杆对准最近点设 A，再对准最远点设 B");
        } else {
            setStatus(subjectLocked
                    ? "主体已锁定（" + diopterLabel(subjectDiopters) + "），按快门自动堆栈"
                    : "点一下主体，或点「识别主体」");
        }
    }

    private void buildDepthButtons() {
        depthRow.removeAllViews();
        for (int i = 0; i < DEPTH_LABELS.length; i++) {
            Button b = chipButton(DEPTH_LABELS[i]);
            b.setTextSize(11);
            styleChip(b, i == depthIndex && manualFrames == 0);
            final int idx = i;
            b.setOnClickListener(v -> {
                depthIndex = idx;
                manualFrames = 0;
                buildDepthButtons();
            });
            depthRow.addView(b, weightParams());
        }
    }

    /** Live luminance histogram with over/under-exposure warning. */
    private final class HistogramView extends View {
        private final Paint paint = new Paint();
        private final int[] bins = new int[64];
        private final int[] binsR = new int[64];
        private final int[] binsG = new int[64];
        private final int[] binsB = new int[64];
        private float clipPct = 0f;

        HistogramView(Context context) {
            super(context);
        }

        void update(int[] newBins, int[] r, int[] g, int[] b, float clip) {
            System.arraycopy(newBins, 0, bins, 0, bins.length);
            if (r != null) System.arraycopy(r, 0, binsR, 0, 64);
            if (g != null) System.arraycopy(g, 0, binsG, 0, 64);
            if (b != null) System.arraycopy(b, 0, binsB, 0, 64);
            clipPct = clip;
            invalidate();
        }

        @Override
        protected void onDraw(Canvas canvas) {
            int max = 1;
            for (int v : bins) max = Math.max(max, v);
            float bw = getWidth() / 64f;
            // RGB channels first (translucent, additive feel), luma on top.
            drawBins(canvas, binsR, max, bw, Color.argb(110, 255, 80, 70));
            drawBins(canvas, binsG, max, bw, Color.argb(110, 90, 255, 140));
            drawBins(canvas, binsB, max, bw, Color.argb(110, 90, 150, 255));
            for (int i = 0; i < 64; i++) {
                float h = (float) Math.sqrt(bins[i] / (double) max)
                        * (getHeight() - dp(14));
                paint.setColor(i >= 62 && clipPct > 1f
                        ? Color.rgb(255, 70, 60) : Color.argb(150, 235, 245, 240));
                canvas.drawRect(i * bw, getHeight() - h, (i + 1) * bw - 1,
                        getHeight(), paint);
            }
            if (clipPct > 1f) {
                paint.setColor(Color.rgb(255, 90, 80));
                paint.setTextSize(dp(10));
                canvas.drawText(String.format(Locale.US, "过曝 %.0f%%", clipPct),
                        dp(4), dp(12), paint);
            }
        }

        private void drawBins(Canvas canvas, int[] channel, int max,
                              float bw, int color) {
            paint.setColor(color);
            for (int i = 0; i < 64; i++) {
                float h = (float) Math.sqrt(channel[i] / (double) max)
                        * (getHeight() - dp(14));
                canvas.drawRect(i * bw, getHeight() - h, (i + 1) * bw - 1,
                        getHeight(), paint);
            }
        }
    }

    /** Red subject bounding box overlay. */
    private final class SubjectBoxView extends View {
        private final Paint paint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint textPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private float[] rect;

        SubjectBoxView(Context context) {
            super(context);
            paint.setColor(Color.rgb(255, 45, 45));
            paint.setStyle(Paint.Style.STROKE);
            paint.setStrokeWidth(dp(2));
            textPaint.setColor(Color.rgb(255, 45, 45));
            textPaint.setTextSize(dp(13));
            textPaint.setTypeface(android.graphics.Typeface.DEFAULT_BOLD);
        }

        void show(float l, float t, float r, float b) {
            rect = new float[]{l, t, r, b};
            invalidate();
        }

        void hideBox() {
            rect = null;
            invalidate();
        }

        @Override
        protected void onDraw(Canvas canvas) {
            if (rect == null) return;
            float l = rect[0] * getWidth();
            float t = rect[1] * getHeight();
            float r = rect[2] * getWidth();
            float b = rect[3] * getHeight();
            float corner = dp(22);
            paint.setStrokeWidth(dp(3));
            // corner brackets
            canvas.drawLine(l, t, l + corner, t, paint);
            canvas.drawLine(l, t, l, t + corner, paint);
            canvas.drawLine(r - corner, t, r, t, paint);
            canvas.drawLine(r, t, r, t + corner, paint);
            canvas.drawLine(l, b - corner, l, b, paint);
            canvas.drawLine(l, b, l + corner, b, paint);
            canvas.drawLine(r - corner, b, r, b, paint);
            canvas.drawLine(r, b - corner, r, b, paint);
            paint.setStrokeWidth(dp(1));
            paint.setAlpha(140);
            canvas.drawRect(l, t, r, b, paint);
            paint.setAlpha(255);
            canvas.drawText("主体", l + dp(4), Math.max(dp(16), t - dp(6)), textPaint);
        }
    }

    /** Dual-thumb focus range slider (far left, near right), like the
     *  reference app's Focus Bracketing range bar with frame ticks. */
    private final class RangeSliderView extends View {
        private final Paint paint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint textPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private int dragging = -1; // 0 = far thumb, 1 = near thumb

        RangeSliderView(Context context) {
            super(context);
            textPaint.setTextSize(dp(11));
            textPaint.setColor(Color.WHITE);
        }

        private float xFor(float diopters) {
            float pad = dp(18);
            float frac = maxDiopters > 0 ? diopters / maxDiopters : 0f;
            return pad + frac * (getWidth() - 2 * pad);
        }

        private float dioptersFor(float x) {
            float pad = dp(18);
            float frac = (x - pad) / Math.max(1f, getWidth() - 2 * pad);
            frac = Math.max(0f, Math.min(1f, frac));
            return frac * maxDiopters;
        }

        @Override
        protected void onDraw(Canvas canvas) {
            float cy = getHeight() * 0.62f;
            float left = xFor(0);
            float right = xFor(maxDiopters);
            paint.setStrokeWidth(dp(3));
            paint.setColor(Color.rgb(70, 76, 84));
            canvas.drawLine(left, cy, right, cy, paint);
            // frame ticks between far and near
            int frames = frameCount();
            paint.setStrokeWidth(dp(1));
            paint.setColor(Color.argb(160, 46, 230, 107));
            for (int i = 0; i < frames; i++) {
                float t = frames == 1 ? 0 : i / (float) (frames - 1);
                float d = farDiopters + (nearDiopters - farDiopters) * t;
                float x = xFor(d);
                canvas.drawLine(x, cy - dp(6), x, cy + dp(6), paint);
            }
            paint.setStrokeWidth(dp(4));
            paint.setColor(ORANGE);
            canvas.drawLine(xFor(farDiopters), cy, xFor(nearDiopters), cy, paint);
            paint.setStyle(Paint.Style.FILL);
            canvas.drawCircle(xFor(farDiopters), cy, dp(9), paint);
            canvas.drawCircle(xFor(nearDiopters), cy, dp(9), paint);
            String farLabel = maxDiopters > 0
                    ? String.format(Locale.US, "%.2f", farDiopters / maxDiopters) : "0";
            String nearLabel = maxDiopters > 0
                    ? String.format(Locale.US, "%.2f", nearDiopters / maxDiopters) : "0";
            canvas.drawText(farLabel, xFor(farDiopters) - dp(12), dp(14), textPaint);
            canvas.drawText(nearLabel, xFor(nearDiopters) - dp(12), dp(14), textPaint);
        }

        @Override
        public boolean onTouchEvent(MotionEvent event) {
            if (maxDiopters <= 0 || busy) return true;
            float x = event.getX();
            switch (event.getAction()) {
                case MotionEvent.ACTION_DOWN:
                    dragging = Math.abs(x - xFor(farDiopters))
                            < Math.abs(x - xFor(nearDiopters)) ? 0 : 1;
                    // fall through
                case MotionEvent.ACTION_MOVE:
                    float d = dioptersFor(x);
                    if (dragging == 0) {
                        farDiopters = Math.min(d, nearDiopters - 0.05f);
                        manualFocusDiopters = farDiopters;
                    } else {
                        nearDiopters = Math.max(d, farDiopters + 0.05f);
                        manualFocusDiopters = nearDiopters;
                    }
                    focusBar.setProgress(Math.round(manualFocusDiopters / maxDiopters * 1000));
                    updateFocusLabel();
                    updateRangeLabel();
                    updatePreview();
                    break;
                case MotionEvent.ACTION_UP:
                case MotionEvent.ACTION_CANCEL:
                    dragging = -1;
                    break;
            }
            return true;
        }
    }

    /** Focus reticle overlay. */
    private final class ReticleView extends View {
        private float cx = -1, cy = -1, halfW = 60, halfH = 60;
        private String label = "";
        private int color = ORANGE;
        private final Paint paint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint textPaint = new Paint(Paint.ANTI_ALIAS_FLAG);

        ReticleView(Context context) {
            super(context);
            paint.setStyle(Paint.Style.STROKE);
            paint.setStrokeWidth(dp(2));
            textPaint.setTextSize(dp(13));
            textPaint.setTypeface(android.graphics.Typeface.DEFAULT_BOLD);
        }

        void show(float nx, float ny, float wFrac, float hFrac, String text, int color) {
            cx = nx * getWidth();
            cy = ny * getHeight();
            halfW = wFrac * getWidth() / 2f;
            halfH = hFrac * getHeight() / 2f;
            label = text;
            this.color = color;
            invalidate();
        }

        void hide() {
            cx = -1;
            invalidate();
        }

        @Override
        protected void onDraw(Canvas canvas) {
            if (cx < 0) return;
            paint.setColor(color);
            RectF rect = new RectF(cx - halfW, cy - halfH, cx + halfW, cy + halfH);
            canvas.drawRoundRect(rect, dp(10), dp(10), paint);
            if (!label.isEmpty()) {
                textPaint.setColor(color);
                float tw = textPaint.measureText(label);
                canvas.drawText(label, cx - tw / 2f, rect.top - dp(8), textPaint);
            }
        }
    }

    // ---------------------------------------------------------------
    // Lens enumeration
    // ---------------------------------------------------------------
    private void enumerateLenses() {
        lenses.clear();
        StringBuilder diag = new StringBuilder();
        diag.append("镜头枚举（全部 cameraId）：\n");
        try {
            List<String> idList = Arrays.asList(cameraManager.getCameraIdList());
            diag.append("getCameraIdList=").append(idList).append("\n");
            Set<String> addedIds = new HashSet<>();
            // Pass 1: every cameraId the system lists (logical cameras
            // and any standalone physical cameras). One bad id must not
            // kill the rest, and nothing is filtered by manual focus.
            for (String id : idList) {
                try {
                    CameraCharacteristics cc =
                            cameraManager.getCameraCharacteristics(id);
                    Integer facing = cc.get(CameraCharacteristics.LENS_FACING);
                    float[] focals = cc.get(CameraCharacteristics
                            .LENS_INFO_AVAILABLE_FOCAL_LENGTHS);
                    diag.append("id ").append(id)
                            .append(" facing=").append(facing)
                            .append(" focals=").append(Arrays.toString(focals));
                    if (facing != null
                            && facing == CameraCharacteristics.LENS_FACING_FRONT) {
                        diag.append(" → 前置，跳过\n");
                        continue;
                    }
                    LensInfo info = new LensInfo();
                    info.id = id;
                    info.openId = id;
                    info.physicalId = null;
                    info.characteristics = cc;
                    info.logicalCharacteristics = cc;
                    fillLensInfo(info, cc);
                    lenses.add(info);
                    addedIds.add(id);
                    diag.append(" → 已列出（").append(info.typeName)
                            .append(facing == null ? "，朝向未公布按后置处理" : "")
                            .append("）\n");
                } catch (Exception e) {
                    diag.append("id ").append(id).append(" 读取失败：")
                            .append(e.getMessage()).append("\n");
                }
            }
            // Pass 2: hidden physical sub-lenses of logical multi
            // cameras, opened through the logical parent. A physical id
            // already listed standalone in pass 1 is not duplicated;
            // every other physical lens gets its own entry, main
            // camera included.
            for (String id : idList) {
                Set<String> physicalIds = null;
                CameraCharacteristics cc = null;
                try {
                    cc = cameraManager.getCameraCharacteristics(id);
                    physicalIds = cc.getPhysicalCameraIds();
                } catch (Exception e) {
                    diag.append("id ").append(id)
                            .append(" 物理镜头列表读取失败：")
                            .append(e.getMessage()).append("\n");
                }
                diag.append("id ").append(id).append(" 物理子镜头=")
                        .append(physicalIds).append("\n");
                if (physicalIds == null || cc == null) continue;
                LensInfo parent = null;
                for (LensInfo l : lenses) {
                    if (l.physicalId == null && id.equals(l.id)) parent = l;
                }
                for (String pid : physicalIds) {
                    if (addedIds.contains(pid)) {
                        diag.append("  物理 ").append(pid)
                                .append(" 已作为独立镜头列出，不重复\n");
                        continue;
                    }
                    try {
                        CameraCharacteristics pcc =
                                cameraManager.getCameraCharacteristics(pid);
                        Integer pf = pcc.get(CameraCharacteristics.LENS_FACING);
                        if (pf != null && pf == CameraCharacteristics
                                .LENS_FACING_FRONT) {
                            diag.append("  物理 ").append(pid)
                                    .append(" 前置，跳过\n");
                            continue;
                        }
                        LensInfo phys = new LensInfo();
                        phys.id = pid;
                        phys.openId = id;
                        phys.physicalId = pid;
                        phys.characteristics = pcc;
                        phys.logicalCharacteristics = cc;
                        fillLensInfo(phys, pcc);
                        if (parent != null) {
                            if (phys.zoomRange == null) {
                                phys.zoomRange = parent.zoomRange;
                            }
                            phys.activeArray = parent.activeArray;
                            // Capabilities (manual sensor etc.) are often
                            // only advertised on the logical parent.
                            phys.manualSensor = phys.manualSensor
                                    || parent.manualSensor;
                            phys.ultraHighRes = phys.ultraHighRes
                                    || parent.ultraHighRes;
                        }
                        lenses.add(phys);
                        addedIds.add(pid);
                        diag.append("  物理 ").append(pid).append(" → 已列出（")
                                .append(phys.typeName).append(" ")
                                .append(String.format(Locale.US, "%.1fmm",
                                        phys.focalMm)).append("）\n");
                    } catch (Exception e) {
                        diag.append("  物理 ").append(pid).append(" 读取失败：")
                                .append(e.getMessage()).append("\n");
                    }
                }
            }
        } catch (CameraAccessException e) {
            diag.append("读取镜头列表失败：").append(e.getMessage()).append("\n");
            setStatus("读取镜头列表失败：" + e.getMessage());
        }
        // A logical multi-camera entry duplicates one of its physical
        // lenses (same focal + sensor array); keep the physical entry
        // (it falls back to the logical parent when opening) so the
        // chip row shows one chip per real lens: ultra-wide/main/tele.
        List<LensInfo> deduped = new ArrayList<>();
        for (LensInfo l : lenses) {
            boolean duplicateOfPhysical = false;
            if (l.physicalId == null) {
                for (LensInfo other : lenses) {
                    if (other.physicalId != null
                            && Math.abs(other.focalMm - l.focalMm) < 0.15f
                            && String.valueOf(other.sensorPixelArray)
                                    .equals(String.valueOf(l.sensorPixelArray))) {
                        duplicateOfPhysical = true;
                        diag.append("逻辑镜头 id ").append(l.id)
                                .append(" 与物理镜头 ").append(other.id)
                                .append(" 同焦距同传感器，合并为一颗\n");
                        break;
                    }
                }
            }
            if (!duplicateOfPhysical) deduped.add(l);
        }
        lenses.clear();
        lenses.addAll(deduped);
        // Ultra-wide -> main -> tele, so all chips read left to right.
        lenses.sort((a, b) -> {
            int byFocal = Float.compare(a.focalMm, b.focalMm);
            return byFocal != 0 ? byFocal
                    : Double.compare(b.maxMp(), a.maxMp());
        });
        diag.append("最终可选镜头 ").append(lenses.size()).append(" 颗：");
        for (LensInfo l : lenses) {
            diag.append(" [").append(l.typeName).append(" ")
                    .append(String.format(Locale.US, "%.1fmm", l.focalMm))
                    .append(" id=").append(l.id)
                    .append(l.physicalId != null ? " 物理" : "").append("]");
        }
        diag.append("\n");
        lensDiagText = diag.toString();
        // Restore the previously chosen lens when it still exists.
        currentLens = null;
        if (!savedLensKey.isEmpty()) {
            for (LensInfo l : lenses) {
                if (l.key().equals(savedLensKey)) currentLens = l;
            }
        }
        if (currentLens == null) {
            LensInfo best = null;
            for (LensInfo l : lenses) {
                if (l.minFocusDiopters > 0
                        && (best == null || l.focalMm > best.focalMm
                        || (l.focalMm == best.focalMm && l.maxMp() > best.maxMp()))) {
                    best = l;
                }
            }
            currentLens = best != null ? best : (lenses.isEmpty() ? null : lenses.get(0));
        }
        updatePixelInfo();
    }

    private void fillLensInfo(LensInfo info, CameraCharacteristics cc) {
        float[] focals = cc.get(CameraCharacteristics.LENS_INFO_AVAILABLE_FOCAL_LENGTHS);
        info.focalMm = (focals != null && focals.length > 0) ? focals[0] : 0f;
        Float minFocus = cc.get(CameraCharacteristics.LENS_INFO_MINIMUM_FOCUS_DISTANCE);
        info.minFocusDiopters = minFocus != null ? minFocus : 0f;
        Integer orientation = cc.get(CameraCharacteristics.SENSOR_ORIENTATION);
        info.sensorOrientation = orientation != null ? orientation : 90;
        info.zoomRange = cc.get(CameraCharacteristics.CONTROL_ZOOM_RATIO_RANGE);
        info.activeArray = cc.get(CameraCharacteristics.SENSOR_INFO_ACTIVE_ARRAY_SIZE);
        info.apertures = cc.get(CameraCharacteristics.LENS_INFO_AVAILABLE_APERTURES);
        info.isoRange = cc.get(CameraCharacteristics.SENSOR_INFO_SENSITIVITY_RANGE);
        info.sensorPixelArray = cc.get(CameraCharacteristics.SENSOR_INFO_PIXEL_ARRAY_SIZE);
        Integer calib = cc.get(CameraCharacteristics.LENS_INFO_FOCUS_DISTANCE_CALIBRATION);
        info.focusCalibration = calib != null ? calib : -1;
        int[] caps = cc.get(CameraCharacteristics.REQUEST_AVAILABLE_CAPABILITIES);
        if (caps != null) {
            for (int cap : caps) {
                if (cap == CameraCharacteristics
                        .REQUEST_AVAILABLE_CAPABILITIES_ULTRA_HIGH_RESOLUTION_SENSOR) {
                    info.ultraHighRes = true;
                }
                if (cap == CameraCharacteristics
                        .REQUEST_AVAILABLE_CAPABILITIES_MANUAL_SENSOR) {
                    info.manualSensor = true;
                }
            }
        }
        // Equivalent focal length from physical sensor size (geometry).
        try {
            SizeF phys = cc.get(CameraCharacteristics.SENSOR_INFO_PHYSICAL_SIZE);
            if (phys != null && info.focalMm > 0
                    && phys.getWidth() > 0 && phys.getHeight() > 0) {
                double diag = Math.hypot(phys.getWidth(), phys.getHeight());
                info.equivFocalMm = (float) (info.focalMm * 43.27 / diag);
            }
        } catch (Exception ignored) {
        }
        float eq = info.equivFocalMm > 0 ? info.equivFocalMm : info.focalMm * 6f;
        info.typeName = eq < 20 ? "超广角" : eq < 35 ? "主摄"
                : eq < 70 ? "中焦" : "长焦";
        if (Build.VERSION.SDK_INT >= 31) {
            try {
                info.maxSensorPixelArray = cc.get(CameraCharacteristics
                        .SENSOR_INFO_PIXEL_ARRAY_SIZE_MAXIMUM_RESOLUTION);
                if (info.maxSensorPixelArray != null) info.ultraHighRes = true;
            } catch (Exception ignored) {
            }
        }
        collectLensSizes(info, cc);
        // Chosen size: persisted choice, else the largest advertised size.
        String saved = selectedSizeByLens.get(info.key());
        info.chosen = null;
        if (saved != null) {
            for (SizeOption o : info.sizes) {
                if ((o.size.getWidth() + "×" + o.size.getHeight()).equals(saved)) {
                    info.chosen = o;
                }
            }
        }
        if (info.chosen == null && !info.sizes.isEmpty()) {
            info.chosen = info.sizes.get(0);
        }
    }

    /** All JPEG sizes a lens advertises: standard list, high-resolution
     *  list, and (API 31+) the maximum-resolution sensor-mode list. */
    private void collectLensSizes(LensInfo info, CameraCharacteristics cc) {
        Map<String, SizeOption> bySize = new HashMap<>();
        StreamConfigurationMap map = cc.get(
                CameraCharacteristics.SCALER_STREAM_CONFIGURATION_MAP);
        if (map != null) {
            addSizes(bySize, map.getOutputSizes(ImageFormat.JPEG), 0);
            try {
                addSizes(bySize, map.getHighResolutionOutputSizes(ImageFormat.JPEG), 1);
            } catch (Exception ignored) {
            }
        }
        if (Build.VERSION.SDK_INT >= 31) {
            try {
                StreamConfigurationMap maxMap = cc.get(CameraCharacteristics
                        .SCALER_STREAM_CONFIGURATION_MAP_MAXIMUM_RESOLUTION);
                if (maxMap != null) {
                    addSizes(bySize, maxMap.getOutputSizes(ImageFormat.JPEG), 2);
                    try {
                        addSizes(bySize,
                                maxMap.getHighResolutionOutputSizes(ImageFormat.JPEG), 2);
                    } catch (Exception ignored) {
                    }
                }
            } catch (Exception ignored) {
            }
        }
        info.sizes.clear();
        info.sizes.addAll(bySize.values());
        info.sizes.sort((a, b) -> {
            long areaA = (long) a.size.getWidth() * a.size.getHeight();
            long areaB = (long) b.size.getWidth() * b.size.getHeight();
            if (areaA != areaB) return Long.compare(areaB, areaA);
            return Integer.compare(b.source, a.source);
        });
    }

    private void addSizes(Map<String, SizeOption> bySize, Size[] sizes, int source) {
        if (sizes == null) return;
        for (Size sz : sizes) {
            if (sz.getWidth() < 640 || sz.getHeight() < 480) continue;
            String key = sz.getWidth() + "×" + sz.getHeight();
            SizeOption existing = bySize.get(key);
            if (existing == null || source > existing.source) {
                bySize.put(key, new SizeOption(sz, source));
            }
        }
    }

    private String outputSummary() {
        String fmt = outputFormat == Stacker.FORMAT_TIFF16 ? "TIFF16巨图+可查看版"
                : outputFormat == Stacker.FORMAT_JPEG ? "JPEG" : "PNG无损";
        String est = "";
        if (currentLens != null && currentLens.chosen != null) {
            long bytes = Stacker.estimateOutputBytes(
                    currentLens.chosen.size.getWidth(),
                    currentLens.chosen.size.getHeight(), stackerOptions());
            est = "≈" + formatBytes(bytes);
        }
        return fmt + (upscale2x ? "+2×放大" : "") + est;
    }

    private Stacker.Options stackerOptions() {
        Stacker.Options opt = new Stacker.Options();
        opt.maxLongEdge = outputLongEdge;
        opt.format = outputFormat;
        opt.upscale2x = upscale2x;
        opt.sharpen = sharpenLevel == 0 ? 0.35f : sharpenLevel == 2 ? 1.0f : 0.7f;
        opt.linearBlend = linearBlendEnabled;
        opt.vibrance = vibranceEnabled;
        opt.description = "Focus stack · lens "
                + (currentLens != null ? currentLens.label() : "?")
                + " · chosen "
                + (currentLens != null && currentLens.chosen != null
                        ? currentLens.chosen.size.getWidth() + "x"
                                + currentLens.chosen.size.getHeight() : "?")
                + " · actual "
                + (lastActualCaptureSize != null
                        ? lastActualCaptureSize.getWidth() + "x"
                                + lastActualCaptureSize.getHeight() : "?")
                + (upscale2x ? " · 2x upscale (no new detail)" : "");
        return opt;
    }

    /** The always-visible pixel truth line under the zoom row. */
    private void updatePixelInfo() {
        if (pixelInfoText == null) return;
        uiHandler.post(() -> {
            if (currentLens == null) {
                pixelInfoText.setText("没有找到后置镜头");
                return;
            }
            String chosen = currentLens.chosen != null
                    ? currentLens.chosen.size.getWidth() + "×"
                            + currentLens.chosen.size.getHeight()
                            + String.format(Locale.US, " · %.1fMP",
                                    currentLens.chosen.mp())
                    : "未知";
            String actual = lastActualCaptureSize != null
                    ? lastActualCaptureSize.getWidth() + "×"
                            + lastActualCaptureSize.getHeight()
                            + String.format(Locale.US, " · %.1fMP",
                                    lastActualCaptureSize.getWidth()
                                            * (double) lastActualCaptureSize.getHeight()
                                            / 1_000_000.0)
                    : "拍一张后显示";
            String zoomNote = zoomRatio > 1.01f && currentLens.chosen != null
                    ? String.format(Locale.US, " · %.1f×变焦有效约%.1fMP",
                            zoomRatio, currentLens.chosen.mp()
                                    / (zoomRatio * zoomRatio))
                    : "";
            double effectiveMp = currentLens.chosen != null
                    ? currentLens.chosen.mp() / (zoomRatio * zoomRatio) : 0;
            String zoomWarn = zoomRatio > 1.01f && effectiveMp > 0
                    && effectiveMp < 6.0
                    ? "\n⚠ 变焦裁切后有效像素低，建议 1× 或换长焦镜头" : "";
            pixelInfoText.setText(currentLens.typeName + " "
                    + String.format(Locale.US, "%.1fmm", currentLens.focalMm)
                    + (currentLens.physicalId != null ? "（物理）" : "")
                    + " · 选择 " + chosen
                    + "\n实际拍摄 " + actual + zoomNote
                    + " · 输出 " + outputSummary() + zoomWarn);
        });
    }

    private void selectLens(LensInfo lens) {
        if (busy || lens == null) return;
        if (lens != currentLens) {
            currentLens = lens;
            zoomRatio = 1f;
            subjectLocked = false;
            lastActualCaptureSize = null;
            buildLensButtons();
            buildZoomButtons();
            reopenCamera();
        }
        updatePixelInfo();
        saveSettings();
    }

    /** Step 1: every lens with its pixel ceiling. Step 2: its sizes. */
    private void showLensPixelPicker() {
        if (lenses.isEmpty()) {
            toast("没有读取到镜头信息");
            return;
        }
        String[] labels = new String[lenses.size()];
        for (int i = 0; i < lenses.size(); i++) {
            labels[i] = (lenses.get(i) == currentLens ? "● " : "○ ")
                    + lenses.get(i).detailLabel();
        }
        new AlertDialog.Builder(this)
                .setTitle("选择镜头（每个镜头的像素）")
                .setItems(labels, (dialog, which) -> {
                    selectLens(lenses.get(which));
                    showSizePicker(lenses.get(which));
                })
                .setNegativeButton("取消", null)
                .show();
    }

    private void showSizePicker(LensInfo lens) {
        if (lens.sizes.isEmpty()) {
            toast("这个镜头没有公布拍摄尺寸");
            return;
        }
        int count = Math.min(lens.sizes.size(), 40);
        String[] labels = new String[count];
        for (int i = 0; i < count; i++) {
            SizeOption o = lens.sizes.get(i);
            labels[i] = (o == lens.chosen ? "● " : "○ ") + o.label();
        }
        new AlertDialog.Builder(this)
                .setTitle(lens.typeName + " "
                        + String.format(Locale.US, "%.1fmm", lens.focalMm)
                        + " · 选择拍摄像素")
                .setMessage("厂商可能不把最高像素开放给第三方 App，"
                        + "实际拍到多少以界面「实际拍摄」为准。")
                .setItems(labels, (dialog, which) -> {
                    lens.chosen = lens.sizes.get(which);
                    selectedSizeByLens.put(lens.key(),
                            lens.chosen.size.getWidth() + "×"
                                    + lens.chosen.size.getHeight());
                    captureHighest = which == 0;
                    lastActualCaptureSize = null;
                    saveSettings();
                    updatePixelInfo();
                    if (!busy) reopenCamera();
                    toast("已选择 " + lens.chosen.label()
                            + "，拍一张看「实际拍摄」是否一致");
                })
                .setNegativeButton("取消", null)
                .show();
    }

    private void buildLensButtons() {
        lensRow.removeAllViews();
        for (LensInfo lens : lenses) {
            Button b = chipButton(lens.label());
            b.setTextSize(11);
            b.setPadding(dp(6), 0, dp(6), 0);
            b.setContentDescription(lens.detailLabel());
            styleChip(b, lens == currentLens);
            b.setOnClickListener(v -> {
                if (busy) return;
                if (lens == currentLens) {
                    showSizePicker(lens);
                } else {
                    selectLens(lens);
                }
            });
            lensRow.addView(b);
        }
    }

    private void buildZoomButtons() {
        zoomRow.removeAllViews();
        if (currentLens == null || currentLens.zoomRange == null) return;
        float lo = currentLens.zoomRange.getLower();
        float hi = currentLens.zoomRange.getUpper();
        float[] candidates = {0.6f, 1f, 2f, 3f, 5f};
        for (float z : candidates) {
            if (z < lo - 0.01f || z > hi + 0.01f) continue;
            Button b = chipButton(String.format(Locale.US, "%.1f×", z));
            styleChip(b, Math.abs(z - zoomRatio) < 0.01f);
            final float zoom = z;
            b.setOnClickListener(v -> {
                if (busy) return;
                zoomRatio = zoom;
                buildZoomButtons();
                updatePixelInfo();
                updatePreview();
            });
            zoomRow.addView(b);
        }
        View spacer = new View(this);
        zoomRow.addView(spacer, new LinearLayout.LayoutParams(0, 1, 1f));
        Button cacheChip = chipButton("清理缓存");
        cacheChip.setOnClickListener(v -> confirmClearCache());
        zoomRow.addView(cacheChip);
    }

    // ---------------------------------------------------------------
    // Camera open / session
    // ---------------------------------------------------------------
    private void startCameraThread() {
        if (cameraThread != null) return;
        cameraThread = new HandlerThread("macro-camera");
        cameraThread.start();
        cameraHandler = new Handler(cameraThread.getLooper());
    }

    private void stopCameraThread() {
        if (cameraThread == null) return;
        cameraThread.quitSafely();
        try {
            cameraThread.join(500);
        } catch (InterruptedException ignored) {
        }
        cameraThread = null;
        cameraHandler = null;
    }

    private void reopenCamera() {
        closeCamera();
        final int token = ++reopenToken;
        uiHandler.postDelayed(() -> {
            if (token == reopenToken && previewView.isAvailable()
                    && cameraDevice == null) {
                openCamera();
            }
        }, 350);
    }

    private void openCamera() {
        if (currentLens == null) {
            setStatus("没有找到后置镜头");
            return;
        }
        if (checkSelfPermission(Manifest.permission.CAMERA) != PackageManager.PERMISSION_GRANTED) {
            return;
        }
        maxDiopters = currentLens.minFocusDiopters;
        nearDiopters = maxDiopters * 0.90f;
        farDiopters = maxDiopters * 0.55f;
        manualFocusDiopters = nearDiopters;
        Boolean aeLock = currentLens.characteristics.get(
                CameraCharacteristics.CONTROL_AE_LOCK_AVAILABLE);
        aeLockAvailable = aeLock != null && aeLock;
        Boolean awbLock = currentLens.characteristics.get(
                CameraCharacteristics.CONTROL_AWB_LOCK_AVAILABLE);
        awbLockAvailable = awbLock != null && awbLock;
        int[] faceModes = currentLens.characteristics.get(
                CameraCharacteristics.STATISTICS_INFO_AVAILABLE_FACE_DETECT_MODES);
        faceDetectAvailable = faceModes != null && faceModes.length > 1;
        uiHandler.post(() -> {
            focusBar.setProgress(maxDiopters > 0 ? 900 : 0);
            focusBar.setEnabled(maxDiopters > 0);
            updateFocusLabel();
            updateRangeLabel();
            buildZoomButtons();
        });

        StreamConfigurationMap map = currentLens.logicalCharacteristics.get(
                CameraCharacteristics.SCALER_STREAM_CONFIGURATION_MAP);
        if (map == null) {
            setStatus("该镜头不支持 Camera2 输出配置");
            return;
        }
        previewSize = choosePreviewSize(map.getOutputSizes(SurfaceTexture.class));
        captureSize = currentLens.chosen != null ? currentLens.chosen.size
                : chooseCaptureSize(collectJpegSizes(map));
        sessionAttempt = 0;
        updatePixelInfo();
        if (maxDiopters <= 0) {
            setStatus("这个镜头没有开放手动对焦，请换一个镜头");
        }

        imageReader = ImageReader.newInstance(captureSize.getWidth(), captureSize.getHeight(),
                ImageFormat.JPEG, 3);
        if (overlayEnabled()) {
            yuvReader = ImageReader.newInstance(640, 480, ImageFormat.YUV_420_888, 2);
            yuvReader.setOnImageAvailableListener(this::onYuvFrame, cameraHandler);
        }
        try {
            cameraManager.openCamera(currentLens.openId, new CameraDevice.StateCallback() {
                @Override
                public void onOpened(CameraDevice camera) {
                    cameraDevice = camera;
                    createSession(0);
                }

                @Override
                public void onDisconnected(CameraDevice camera) {
                    camera.close();
                    cameraDevice = null;
                    sessionReady = false;
                }

                @Override
                public void onError(CameraDevice camera, int error) {
                    camera.close();
                    cameraDevice = null;
                    sessionReady = false;
                    setStatus("相机打开失败（错误码 " + error + "），请重开 App 或换镜头");
                }
            }, cameraHandler);
        } catch (CameraAccessException | SecurityException e) {
            setStatus("打开相机失败：" + e.getMessage());
        }
    }

    private Size choosePreviewSize(Size[] sizes) {
        Size best = null;
        for (Size s : sizes) {
            if (s.getWidth() > 1920 || s.getHeight() > 1920) continue;
            float ratio = (float) s.getWidth() / s.getHeight();
            if (Math.abs(ratio - 4f / 3f) > 0.05f) continue;
            if (best == null || s.getWidth() > best.getWidth()) best = s;
        }
        if (best == null && sizes.length > 0) best = sizes[0];
        return best;
    }

    private Size[] collectJpegSizes(StreamConfigurationMap map) {
        java.util.LinkedHashSet<Size> all = new java.util.LinkedHashSet<>();
        Size[] normal = map.getOutputSizes(ImageFormat.JPEG);
        if (normal != null) all.addAll(Arrays.asList(normal));
        try {
            Size[] high = map.getHighResolutionOutputSizes(ImageFormat.JPEG);
            if (high != null) all.addAll(Arrays.asList(high));
        } catch (Exception ignored) {
        }
        return all.toArray(new Size[0]);
    }

    private Size chooseCaptureSize(Size[] sizes) {
        long cap = captureHighest ? Long.MAX_VALUE : 4096L * 3072L;
        Size best = null;
        for (Size s : sizes) {
            float ratio = (float) s.getWidth() / s.getHeight();
            if (Math.abs(ratio - 4f / 3f) > 0.06f) continue;
            long area = (long) s.getWidth() * s.getHeight();
            if (area > cap) continue;
            if (best == null || area > (long) best.getWidth() * best.getHeight()) best = s;
        }
        if (best == null) {
            for (Size s : sizes) {
                if (best == null
                        || (long) s.getWidth() * s.getHeight()
                        > (long) best.getWidth() * best.getHeight()) {
                    best = s;
                }
            }
        }
        return best;
    }

    /** Maximum-resolution sensor mode is only needed when the chosen size
     *  was advertised exclusively by the maximum-resolution list. */
    private boolean usePixelMode() {
        return currentLens != null && currentLens.chosen != null
                && currentLens.chosen.source == 2
                && !currentLens.pixelModeUnsupported
                && Build.VERSION.SDK_INT >= 31;
    }

    private Size largestNonPixelModeSize() {
        if (currentLens != null) {
            for (SizeOption o : currentLens.sizes) {
                if (o.source < 2) return o.size;
            }
            if (!currentLens.sizes.isEmpty()) return currentLens.sizes.get(0).size;
        }
        return captureSize;
    }

    /**
     * Session fallback ladder, so the widest range of Android phones works:
     * attempt 0 = physical stream + maximum-resolution mode as chosen,
     * attempt 1 = drop maximum-resolution mode (standard size),
     * attempt 2 = drop physical stream (logical camera),
     * attempt 3 = drop peaking/zebra YUV stream.
     * Every fallback is announced; nothing changes silently.
     */
    private void createSession(int attempt) {
        if (cameraDevice == null || !previewView.isAvailable()) return;
        sessionAttempt = attempt;
        boolean withPeaking = overlayEnabled() && attempt < 3;
        boolean withPixelMode = usePixelMode() && attempt == 0;
        boolean withPhysical = currentLens != null
                && currentLens.physicalId != null
                && !currentLens.physicalUnsupported && attempt < 2;
        sessionPixelMode = withPixelMode;
        sessionPhysical = withPhysical;
        SurfaceTexture texture = previewView.getSurfaceTexture();
        texture.setDefaultBufferSize(previewSize.getWidth(), previewSize.getHeight());
        previewSurface = new Surface(texture);
        List<OutputConfiguration> outputs = new ArrayList<>();
        OutputConfiguration previewOut = new OutputConfiguration(previewSurface);
        OutputConfiguration stillOut = new OutputConfiguration(imageReader.getSurface());
        if (withPhysical) {
            try {
                previewOut.setPhysicalCameraId(currentLens.physicalId);
                stillOut.setPhysicalCameraId(currentLens.physicalId);
            } catch (Exception ignored) {
                withPhysical = false;
                sessionPhysical = false;
            }
        }
        if (withPixelMode && Build.VERSION.SDK_INT >= 31) {
            try {
                stillOut.addSensorPixelModeUsed(
                        CameraMetadata.SENSOR_PIXEL_MODE_MAXIMUM_RESOLUTION);
            } catch (Exception ignored) {
            }
        }
        outputs.add(previewOut);
        outputs.add(stillOut);
        if (withPeaking && yuvReader != null) {
            OutputConfiguration yuvOut = new OutputConfiguration(yuvReader.getSurface());
            if (withPhysical) {
                try {
                    yuvOut.setPhysicalCameraId(currentLens.physicalId);
                } catch (Exception ignored) {
                }
            }
            outputs.add(yuvOut);
        }
        final boolean physicalFinal = withPhysical;
        final boolean pixelFinal = withPixelMode;
        final boolean peakingFinal = withPeaking;
        SessionConfiguration config = new SessionConfiguration(
                SessionConfiguration.SESSION_REGULAR, outputs, sessionExecutor,
                new CameraCaptureSession.StateCallback() {
                    @Override
                    public void onConfigured(CameraCaptureSession session) {
                        captureSession = session;
                        sessionReady = true;
                        configureTransform(previewView.getWidth(), previewView.getHeight());
                        updatePreview();
                        updatePixelInfo();
                        if (maxDiopters > 0 && !busy) updateModeUi();
                    }

                    @Override
                    public void onConfigureFailed(CameraCaptureSession session) {
                        if (attempt == 0 && pixelFinal) {
                            currentLens.pixelModeUnsupported = true;
                            captureSize = largestNonPixelModeSize();
                            if (imageReader != null) imageReader.close();
                            imageReader = ImageReader.newInstance(
                                    captureSize.getWidth(), captureSize.getHeight(),
                                    ImageFormat.JPEG, 3);
                            setStatus("最高分辨率模式被厂商拒绝，已回退到 "
                                    + captureSize.getWidth() + "×"
                                    + captureSize.getHeight()
                                    + "（实际像素以原片为准）");
                            createSession(1);
                        } else if (attempt < 2 && physicalFinal) {
                            currentLens.physicalUnsupported = true;
                            setStatus("物理镜头流不兼容，已改用逻辑镜头（焦距可能由系统切换）");
                            createSession(2);
                        } else if (attempt < 3 && peakingFinal) {
                            peakingEnabled = false;
                            zebraEnabled = false;
                            setStatus("峰值/斑马纹与当前镜头不兼容，已自动关闭");
                            createSession(3);
                        } else {
                            sessionReady = false;
                            setStatus("相机预览配置失败，请换镜头再试");
                        }
                    }
                });
        try {
            cameraDevice.createCaptureSession(config);
        } catch (CameraAccessException e) {
            setStatus("创建相机会话失败：" + e.getMessage());
        }
    }

    private void closeCamera() {
        sessionReady = false;
        if (captureSession != null) {
            captureSession.close();
            captureSession = null;
        }
        if (cameraDevice != null) {
            cameraDevice.close();
            cameraDevice = null;
        }
        if (imageReader != null) {
            imageReader.close();
            imageReader = null;
        }
        if (yuvReader != null) {
            yuvReader.close();
            yuvReader = null;
        }
    }

    private void configureTransform(int viewWidth, int viewHeight) {
        if (previewSize == null || viewWidth == 0 || viewHeight == 0) return;
        uiHandler.post(() -> {
            // Center-crop: identity transform stretches the buffer to the
            // view; scale the longer axis so aspect is preserved and the
            // preview fills the whole screen with no black bars.
            float bufferW = previewSize.getHeight(); // portrait width
            float bufferH = previewSize.getWidth();  // portrait height
            float viewRatio = (float) viewWidth / viewHeight;
            float bufferRatio = bufferW / bufferH;
            Matrix matrix = new Matrix();
            if (viewRatio < bufferRatio) {
                float scaleX = bufferRatio / viewRatio;
                matrix.setScale(scaleX, 1f, viewWidth / 2f, viewHeight / 2f);
            } else {
                float scaleY = viewRatio / bufferRatio;
                matrix.setScale(1f, scaleY, viewWidth / 2f, viewHeight / 2f);
            }
            previewView.setTransform(matrix);
        });
    }

    // ---------------------------------------------------------------
    // Focus peaking overlay from YUV stream
    // ---------------------------------------------------------------
    private void onYuvFrame(ImageReader reader) {
        Image image = null;
        try {
            image = reader.acquireLatestImage();
            if (image == null) return;
            long now = System.currentTimeMillis();
            if (now - lastPeakingAt < 160) return;
            lastPeakingAt = now;
            Image.Plane plane = image.getPlanes()[0];
            ByteBuffer buffer = plane.getBuffer();
            int rowStride = plane.getRowStride();
            int w = image.getWidth();
            int h = image.getHeight();
            int outW = 240;
            int outH = 320;
            int[] overlay = new int[outW * outH];
            // Portrait mapping: portrait(x,y) <- landscape(y, h-1-x) scaled.
            for (int y = 1; y < outH - 1; y++) {
                int lx = y * w / outH;
                for (int x = 1; x < outW - 1; x++) {
                    int ly = h - 1 - x * h / outW;
                    if (lx < 1 || lx >= w - 1 || ly < 1 || ly >= h - 1) continue;
                    int c = buffer.get(ly * rowStride + lx) & 0xFF;
                    int gx = (buffer.get(ly * rowStride + lx + 1) & 0xFF)
                            - (buffer.get(ly * rowStride + lx - 1) & 0xFF);
                    int gy = (buffer.get((ly + 1) * rowStride + lx) & 0xFF)
                            - (buffer.get((ly - 1) * rowStride + lx) & 0xFF);
                    if (c >= 252) {
                        // Zebra stripes (diagonal) mark blown highlights
                        // without painting the whole area solid red.
                        if (zebraEnabled && ((x + y) % 8) < 4) {
                            overlay[y * outW + x] = 0xCCFF3322;
                        }
                    } else if (peakingEnabled
                            && Math.abs(gx) + Math.abs(gy) > peakingThreshold() && c > 24) {
                        overlay[y * outW + x] = peakingColor == 1 ? 0xE6FF3344
                                : peakingColor == 2 ? 0xE6FFFFFF : 0xE600FF66;
                    }
                }
            }
            Bitmap bmp = Bitmap.createBitmap(overlay, outW, outH, Bitmap.Config.ARGB_8888);
            int[] bins = new int[64];
            int[] binsR = new int[64], binsG = new int[64], binsB = new int[64];
            int sampled = 0, clipped = 0;
            // Sampled RGB histogram from the YUV chroma planes.
            Image.Plane uPlane = image.getPlanes().length > 1
                    ? image.getPlanes()[1] : null;
            Image.Plane vPlane = image.getPlanes().length > 2
                    ? image.getPlanes()[2] : null;
            ByteBuffer uBuf = uPlane != null ? uPlane.getBuffer() : null;
            ByteBuffer vBuf = vPlane != null ? vPlane.getBuffer() : null;
            int uRow = uPlane != null ? uPlane.getRowStride() : 0;
            int uPix = uPlane != null ? uPlane.getPixelStride() : 1;
            int vRow = vPlane != null ? vPlane.getRowStride() : 0;
            int vPix = vPlane != null ? vPlane.getPixelStride() : 1;
            for (int yy = 0; yy < h; yy += 12) {
                int base = yy * rowStride;
                for (int xx = 0; xx < w; xx += 12) {
                    int v = buffer.get(base + xx) & 0xFF;
                    bins[v >> 2]++;
                    sampled++;
                    if (v >= 252) clipped++;
                    if (uBuf != null && vBuf != null) {
                        try {
                            int u = (uBuf.get((yy / 2) * uRow
                                    + (xx / 2) * uPix) & 0xFF) - 128;
                            int vv = (vBuf.get((yy / 2) * vRow
                                    + (xx / 2) * vPix) & 0xFF) - 128;
                            int r = clamp255int(Math.round(v + 1.402f * vv));
                            int g = clamp255int(Math.round(
                                    v - 0.344f * u - 0.714f * vv));
                            int b = clamp255int(Math.round(v + 1.772f * u));
                            binsR[r >> 2]++;
                            binsG[g >> 2]++;
                            binsB[b >> 2]++;
                        } catch (Exception ignored) {
                        }
                    }
                }
            }
            float clipPct = sampled > 0 ? clipped * 100f / sampled : 0f;
            uiHandler.post(() -> {
                peakingView.setImageBitmap(bmp);
                if (histogramView != null) {
                    histogramView.update(bins, binsR, binsG, binsB, clipPct);
                }
            });
        } catch (Exception ignored) {
        } finally {
            if (image != null) image.close();
        }
    }

    // ---------------------------------------------------------------
    // Capture requests / autofocus
    // ---------------------------------------------------------------
    private void applyCommonSettings(CaptureRequest.Builder builder, boolean lock3A,
                                     Float manualDiopters) {
        builder.set(CaptureRequest.CONTROL_MODE, CaptureRequest.CONTROL_MODE_AUTO);
        if (manualDiopters != null && maxDiopters > 0) {
            builder.set(CaptureRequest.CONTROL_AF_MODE, CaptureRequest.CONTROL_AF_MODE_OFF);
            builder.set(CaptureRequest.LENS_FOCUS_DISTANCE,
                    Math.max(0f, Math.min(maxDiopters, manualDiopters)));
        } else if (afState == AfState.MANUAL && maxDiopters > 0) {
            builder.set(CaptureRequest.CONTROL_AF_MODE, CaptureRequest.CONTROL_AF_MODE_OFF);
            builder.set(CaptureRequest.LENS_FOCUS_DISTANCE,
                    Math.max(0f, Math.min(maxDiopters, manualFocusDiopters)));
        } else if (afState == AfState.TAP && tapRegion != null) {
            builder.set(CaptureRequest.CONTROL_AF_MODE, CaptureRequest.CONTROL_AF_MODE_AUTO);
            builder.set(CaptureRequest.CONTROL_AF_REGIONS, new MeteringRectangle[]{tapRegion});
            builder.set(CaptureRequest.CONTROL_AE_REGIONS, new MeteringRectangle[]{tapRegion});
        } else {
            builder.set(CaptureRequest.CONTROL_AF_MODE,
                    CaptureRequest.CONTROL_AF_MODE_CONTINUOUS_PICTURE);
        }
        builder.set(CaptureRequest.CONTROL_AE_MODE, CaptureRequest.CONTROL_AE_MODE_ON);
        if (currentLens != null) {
            Range<Integer> evRange = currentLens.characteristics.get(
                    CameraCharacteristics.CONTROL_AE_COMPENSATION_RANGE);
            if (evRange != null) {
                int ev = Math.max(evRange.getLower(),
                        Math.min(evRange.getUpper(), exposureCompensation));
                builder.set(CaptureRequest.CONTROL_AE_EXPOSURE_COMPENSATION, ev);
            }
        }
        if (lock3A) {
            if (aeLockAvailable) builder.set(CaptureRequest.CONTROL_AE_LOCK, true);
            if (awbLockAvailable) builder.set(CaptureRequest.CONTROL_AWB_LOCK, true);
        }
        if (currentLens != null && currentLens.zoomRange != null) {
            float z = Math.max(currentLens.zoomRange.getLower(),
                    Math.min(currentLens.zoomRange.getUpper(), zoomRatio));
            builder.set(CaptureRequest.CONTROL_ZOOM_RATIO, z);
        }
        builder.set(CaptureRequest.FLASH_MODE,
                torchOn ? CaptureRequest.FLASH_MODE_TORCH : CaptureRequest.FLASH_MODE_OFF);
        if (faceDetectAvailable) {
            builder.set(CaptureRequest.STATISTICS_FACE_DETECT_MODE,
                    CaptureRequest.STATISTICS_FACE_DETECT_MODE_SIMPLE);
        }
        applyQualityPipeline(builder);
    }

    /** High-quality ISP modes where the device advertises them, OIS on,
     *  video stabilization off (it crops/warps stills). Every key is
     *  capability-gated so older/odd devices simply skip it. */
    private void applyQualityPipeline(CaptureRequest.Builder builder) {
        if (currentLens == null) return;
        CameraCharacteristics cc = currentLens.characteristics;
        try {
            int[] ois = cc.get(CameraCharacteristics
                    .LENS_INFO_AVAILABLE_OPTICAL_STABILIZATION);
            if (ois != null) {
                for (int mode : ois) {
                    if (mode == CameraMetadata.LENS_OPTICAL_STABILIZATION_MODE_ON) {
                        builder.set(CaptureRequest.LENS_OPTICAL_STABILIZATION_MODE,
                                CameraMetadata.LENS_OPTICAL_STABILIZATION_MODE_ON);
                    }
                }
            }
            int[] vs = cc.get(CameraCharacteristics
                    .CONTROL_AVAILABLE_VIDEO_STABILIZATION_MODES);
            if (vs != null) {
                builder.set(CaptureRequest.CONTROL_VIDEO_STABILIZATION_MODE,
                        CameraMetadata.CONTROL_VIDEO_STABILIZATION_MODE_OFF);
            }
            setModeIfAvailable(builder, CaptureRequest.EDGE_MODE,
                    cc.get(CameraCharacteristics.EDGE_AVAILABLE_EDGE_MODES),
                    CameraMetadata.EDGE_MODE_HIGH_QUALITY);
            setModeIfAvailable(builder, CaptureRequest.HOT_PIXEL_MODE,
                    cc.get(CameraCharacteristics.HOT_PIXEL_AVAILABLE_HOT_PIXEL_MODES),
                    CameraMetadata.HOT_PIXEL_MODE_HIGH_QUALITY);
            setModeIfAvailable(builder, CaptureRequest.COLOR_CORRECTION_ABERRATION_MODE,
                    cc.get(CameraCharacteristics.COLOR_CORRECTION_AVAILABLE_ABERRATION_MODES),
                    CameraMetadata.COLOR_CORRECTION_ABERRATION_MODE_HIGH_QUALITY);
            setModeIfAvailable(builder, CaptureRequest.NOISE_REDUCTION_MODE,
                    cc.get(CameraCharacteristics.NOISE_REDUCTION_AVAILABLE_NOISE_REDUCTION_MODES),
                    CameraMetadata.NOISE_REDUCTION_MODE_HIGH_QUALITY);
            builder.set(CaptureRequest.SHADING_MODE,
                    CameraMetadata.SHADING_MODE_HIGH_QUALITY);
            builder.set(CaptureRequest.DISTORTION_CORRECTION_MODE,
                    CameraMetadata.DISTORTION_CORRECTION_MODE_HIGH_QUALITY);
        } catch (Exception ignored) {
        }
    }

    private void setModeIfAvailable(CaptureRequest.Builder builder,
                                    CaptureRequest.Key<Integer> key,
                                    int[] available, int wanted) {
        if (available == null) return;
        for (int mode : available) {
            if (mode == wanted) {
                builder.set(key, wanted);
                return;
            }
        }
    }

    /** Per-request sensor pixel mode (API 31+): preview stays in default
     *  mode, stills switch to maximum resolution only when chosen. */
    private void setPixelMode(CaptureRequest.Builder builder, boolean maximum) {
        if (Build.VERSION.SDK_INT < 31) return;
        try {
            builder.set(CaptureRequest.SENSOR_PIXEL_MODE, maximum
                    ? CameraMetadata.SENSOR_PIXEL_MODE_MAXIMUM_RESOLUTION
                    : CameraMetadata.SENSOR_PIXEL_MODE_DEFAULT);
        } catch (Exception ignored) {
        }
    }

    private final CameraCaptureSession.CaptureCallback previewCallback =
            new CameraCaptureSession.CaptureCallback() {
                @Override
                public void onCaptureCompleted(CameraCaptureSession session,
                                               CaptureRequest request,
                                               TotalCaptureResult result) {
                    Integer lensState = result.get(CaptureResult.LENS_STATE);
                    if (lensState != null) lastLensState = lensState;
                    Integer af = result.get(CaptureResult.CONTROL_AF_STATE);
                    if (af != null) lastAfState = af;
                    Integer iso = result.get(CaptureResult.SENSOR_SENSITIVITY);
                    if (iso != null) lastIso = iso;
                    Long expNs = result.get(CaptureResult.SENSOR_EXPOSURE_TIME);
                    if (expNs != null) lastExposureNs = expNs;
                    long nowMs = System.currentTimeMillis();
                    if (nowMs - lastParamsUiAt > 500) {
                        lastParamsUiAt = nowMs;
                        Float fdNow = result.get(CaptureResult.LENS_FOCUS_DISTANCE);
                        String ss = lastExposureNs > 0
                                ? "1/" + Math.max(1, Math.round(1e9 / lastExposureNs)) : "--";
                        String mf = fdNow != null && fdNow > 0
                                ? diopterLabel(fdNow) : "--";
                        String line = "ISO " + (lastIso > 0 ? lastIso : "--")
                                + "   SS " + ss
                                + "   EV " + String.format(Locale.US, "%.1f",
                                        exposureCompensation * 0.5f)
                                + "   MF " + mf
                                + "   " + (captureSize != null
                                        ? captureSize.getWidth() + "×" + captureSize.getHeight()
                                        : "");
                        uiHandler.post(() -> paramsText.setText(line));
                    }
                    Rect crop = result.get(CaptureResult.SCALER_CROP_REGION);
                    if (crop != null) lastCropRegion = crop;
                    Float fd = result.get(CaptureResult.LENS_FOCUS_DISTANCE);
                    if (fd != null && fd > 0
                            && (lastAfState == CaptureResult.CONTROL_AF_STATE_FOCUSED_LOCKED
                            || lastAfState == CaptureResult.CONTROL_AF_STATE_NOT_FOCUSED_LOCKED
                            || lastAfState == CaptureResult.CONTROL_AF_STATE_PASSIVE_FOCUSED)) {
                        boolean wasLocked = subjectLocked;
                        subjectDiopters = fd;
                        if (afState == AfState.TAP) {
                            subjectLocked = true;
                            if (!wasLocked && !busy && !preciseMode) {
                                buzz(35);
                                setStatus("主体已锁定（" + diopterLabel(fd) + "），按快门自动堆栈");
                            }
                        }
                    }
                    Face[] faces = result.get(CaptureResult.STATISTICS_FACES);
                    if (faces != null && faces.length > 0 && !busy && !preciseMode
                            && afState == AfState.CONTINUOUS) {
                        long now = System.currentTimeMillis();
                        if (now - lastFaceFocusAt > 2500) {
                            lastFaceFocusAt = now;
                            Face largest = faces[0];
                            for (Face f : faces) {
                                if (f.getBounds().width() * f.getBounds().height()
                                        > largest.getBounds().width() * largest.getBounds().height()) {
                                    largest = f;
                                }
                            }
                            Rect b = largest.getBounds();
                            if (currentLens != null && currentLens.activeArray != null) {
                                float nx = 1f - b.centerY() / (float) currentLens.activeArray.height();
                                float ny = b.centerX() / (float) currentLens.activeArray.width();
                                uiHandler.post(() -> {
                                    reticleView.show(nx, ny, 0.22f, 0.16f, "人脸", GREEN);
                                    onTapSubject(nx, ny);
                                });
                            }
                        }
                    }
                }
            };

    private void updatePreview() {
        if (!sessionReady || captureSession == null || cameraDevice == null) return;
        try {
            CaptureRequest.Builder builder =
                    cameraDevice.createCaptureRequest(CameraDevice.TEMPLATE_PREVIEW);
            if (previewSurface == null || !previewSurface.isValid()) return;
            builder.addTarget(previewSurface);
            if (overlayEnabled() && yuvReader != null) builder.addTarget(yuvReader.getSurface());
            applyCommonSettings(builder, false, null);
            setPixelMode(builder, false);
            captureSession.setRepeatingRequest(builder.build(), previewCallback, cameraHandler);
        } catch (CameraAccessException | IllegalStateException ignored) {
        }
    }

    /** Tap-to-focus: normalized view coordinates -> sensor metering region. */
    private void onTapSubject(float nx, float ny) {
        if (!sessionReady || currentLens == null || currentLens.activeArray == null) return;
        reticleView.show(nx, ny, 0.20f, 0.14f, "主体", ORANGE);
        Rect active = currentLens.activeArray;
        Rect crop = lastCropRegion != null ? lastCropRegion : active;
        // Portrait back camera: view(nx,ny) -> sensor(ny, 1-nx) within crop.
        int cx = crop.left + Math.round(ny * crop.width());
        int cy = crop.top + Math.round((1f - nx) * crop.height());
        int half = Math.max(60, crop.width() / 12);
        Rect region = new Rect(
                Math.max(active.left, cx - half), Math.max(active.top, cy - half),
                Math.min(active.right, cx + half), Math.min(active.bottom, cy + half));
        tapRegion = new MeteringRectangle(region, MeteringRectangle.METERING_WEIGHT_MAX);
        subjectLocked = false;
        if (!preciseMode) afState = AfState.TAP;
        setStatus("正在对焦主体…");
        updatePreview();
        // One-shot AF trigger.
        try {
            CaptureRequest.Builder builder =
                    cameraDevice.createCaptureRequest(CameraDevice.TEMPLATE_PREVIEW);
            builder.addTarget(previewSurface);
            if (overlayEnabled() && yuvReader != null) builder.addTarget(yuvReader.getSurface());
            applyCommonSettings(builder, false, null);
            builder.set(CaptureRequest.CONTROL_AF_MODE, CaptureRequest.CONTROL_AF_MODE_AUTO);
            builder.set(CaptureRequest.CONTROL_AF_REGIONS, new MeteringRectangle[]{tapRegion});
            builder.set(CaptureRequest.CONTROL_AF_TRIGGER, CaptureRequest.CONTROL_AF_TRIGGER_START);
            captureSession.capture(builder.build(), previewCallback, cameraHandler);
        } catch (CameraAccessException | IllegalStateException ignored) {
        }
    }

    /** Simple saliency-based subject detection on the preview bitmap. */
    private void autoDetectSubject() {
        if (busy || !previewView.isAvailable()) return;
        setStatus("正在识别主体…");
        Bitmap previewBmp = previewView.getBitmap(192, 256);
        if (previewBmp == null) {
            setStatus("识别失败，请直接点一下主体");
            return;
        }
        new Thread(() -> {
            try {
                Bitmap bmp = previewBmp;
                int w = bmp.getWidth();
                int h = bmp.getHeight();
                int[] px = new int[w * h];
                bmp.getPixels(px, 0, w, 0, 0, w, h);
                bmp.recycle();
                int cols = 8, rows = 10;
                double[][] cellScores = new double[rows][cols];
                double bestScore = -1;
                int bestCol = cols / 2, bestRow = rows / 2;
                for (int r = 0; r < rows; r++) {
                    for (int c = 0; c < cols; c++) {
                        double score = 0;
                        int x0 = c * w / cols, x1 = (c + 1) * w / cols;
                        int y0 = r * h / rows, y1 = (r + 1) * h / rows;
                        for (int y = y0 + 1; y < y1 - 1; y += 2) {
                            for (int x = x0 + 1; x < x1 - 1; x += 2) {
                                int gx = luminance(px[y * w + x + 1]) - luminance(px[y * w + x - 1]);
                                int gy = luminance(px[(y + 1) * w + x]) - luminance(px[(y - 1) * w + x]);
                                score += Math.abs(gx) + Math.abs(gy);
                            }
                        }
                        // Center bias: subjects are usually near the middle.
                        double distC = Math.hypot(c - (cols - 1) / 2.0, r - (rows - 1) / 2.0);
                        score *= 1.0 - distC * 0.07;
                        cellScores[r][c] = score;
                        if (score > bestScore) {
                            bestScore = score;
                            bestCol = c;
                            bestRow = r;
                        }
                    }
                }
                float nx = (bestCol + 0.5f) / cols;
                float ny = (bestRow + 0.5f) / rows;
                // Bounding box of high-saliency cells around the peak.
                double threshold = bestScore * 0.45;
                int minC = bestCol, maxC = bestCol, minR = bestRow, maxR = bestRow;
                for (int r = 0; r < rows; r++) {
                    for (int c = 0; c < cols; c++) {
                        if (cellScores[r][c] >= threshold
                                && Math.abs(c - bestCol) <= 2 && Math.abs(r - bestRow) <= 3) {
                            minC = Math.min(minC, c);
                            maxC = Math.max(maxC, c);
                            minR = Math.min(minR, r);
                            maxR = Math.max(maxR, r);
                        }
                    }
                }
                float bl = Math.max(0.02f, minC / (float) cols - 0.03f);
                float bt = Math.max(0.02f, minR / (float) rows - 0.02f);
                float br = Math.min(0.98f, (maxC + 1) / (float) cols + 0.03f);
                float bb = Math.min(0.98f, (maxR + 1) / (float) rows + 0.02f);
                if (br - bl < 0.22f) { bl = Math.max(0.02f, nx - 0.14f); br = Math.min(0.98f, nx + 0.14f); }
                if (bb - bt < 0.18f) { bt = Math.max(0.02f, ny - 0.11f); bb = Math.min(0.98f, ny + 0.11f); }
                final float fl = bl, ft = bt, fr = br, fb = bb;
                uiHandler.post(() -> setSubjectBox(fl, ft, fr, fb));
            } catch (Exception e) {
                setStatus("识别失败，请直接点一下主体");
            }
        }, "subject-detect").start();
    }

    /** Store subject box, autofocus its center, auto-zoom so the subject
     *  fills the frame, and keep tracking the subject. */
    private void setSubjectBox(float l, float t, float r, float b) {
        float boxW = r - l;
        float boxH = b - t;
        float cx = (l + r) / 2f;
        float cy = (t + b) / 2f;
        // Auto zoom: subject should fill ~72% of frame width.
        if (currentLens != null && currentLens.zoomRange != null && boxW < 0.62f) {
            float hi = Math.min(currentLens.zoomRange.getUpper(), 8f);
            float lo = currentLens.zoomRange.getLower();
            float newZoom = Math.max(lo, Math.min(hi, zoomRatio * 0.72f / boxW));
            if (newZoom > zoomRatio + 0.05f) {
                float scale = newZoom / zoomRatio;
                zoomRatio = newZoom;
                boxW = Math.min(0.96f, boxW * scale);
                boxH = Math.min(0.96f, boxH * scale);
                l = cx - boxW / 2f;
                r = cx + boxW / 2f;
                t = cy - boxH / 2f;
                b = cy + boxH / 2f;
                buildZoomButtons();
                updatePreview();
                setStatus(String.format(Locale.US,
                        "主体已框选，自动变焦到 %.1f×，按快门开始堆栈", zoomRatio));
            } else {
                setStatus("主体已框选，正在跟踪对焦，按快门开始堆栈");
            }
        } else {
            setStatus("主体已框选，正在跟踪对焦，按快门开始堆栈");
        }
        subjectRect = new float[]{l, t, r, b};
        subjectBoxView.show(l, t, r, b);
        captureTrackTemplate(cx, cy);
        onTapSubject(cx, cy);
    }

    /** Remember a small grayscale patch at the subject center for tracking. */
    private void captureTrackTemplate(float cx, float cy) {
        try {
            if (!previewView.isAvailable()) return;
            Bitmap bmp = previewView.getBitmap(192, 256);
            if (bmp == null) return;
            int w = bmp.getWidth();
            int h = bmp.getHeight();
            int[] px = new int[w * h];
            bmp.getPixels(px, 0, w, 0, 0, w, h);
            bmp.recycle();
            trackTemplateW = 28;
            trackTemplateH = 28;
            trackTemplate = new int[trackTemplateW * trackTemplateH];
            int x0 = clampInt(Math.round(cx * w) - trackTemplateW / 2, 0, w - trackTemplateW);
            int y0 = clampInt(Math.round(cy * h) - trackTemplateH / 2, 0, h - trackTemplateH);
            for (int y = 0; y < trackTemplateH; y++) {
                for (int x = 0; x < trackTemplateW; x++) {
                    trackTemplate[y * trackTemplateW + x] =
                            luminance(px[(y0 + y) * w + x0 + x]);
                }
            }
        } catch (Exception ignored) {
        }
    }

    private static int clampInt(int v, int lo, int hi) {
        return Math.max(lo, Math.min(hi, v));
    }

    /** Continuously follow the boxed subject: move the red box with it and
     *  re-run autofocus whenever it drifts, so focus and framing stay on
     *  the subject (insects move, hands shake). */
    private void trackSubjectOnce() {
        if (subjectRect == null || trackTemplate == null || busy
                || !previewView.isAvailable()) return;
        Bitmap bmp = previewView.getBitmap(192, 256);
        if (bmp == null) return;
        int w = bmp.getWidth();
        int h = bmp.getHeight();
        int[] px = new int[w * h];
        bmp.getPixels(px, 0, w, 0, 0, w, h);
        bmp.recycle();
        float cx = (subjectRect[0] + subjectRect[2]) / 2f;
        float cy = (subjectRect[1] + subjectRect[3]) / 2f;
        int centerX = Math.round(cx * w);
        int centerY = Math.round(cy * h);
        int search = 26;
        long bestScore = Long.MAX_VALUE;
        int bestDx = 0, bestDy = 0;
        for (int dy = -search; dy <= search; dy += 2) {
            for (int dx = -search; dx <= search; dx += 2) {
                int x0 = centerX + dx - trackTemplateW / 2;
                int y0 = centerY + dy - trackTemplateH / 2;
                if (x0 < 0 || y0 < 0 || x0 + trackTemplateW >= w
                        || y0 + trackTemplateH >= h) continue;
                long score = 0;
                for (int y = 0; y < trackTemplateH; y += 2) {
                    for (int x = 0; x < trackTemplateW; x += 2) {
                        score += Math.abs(luminance(px[(y0 + y) * w + x0 + x])
                                - trackTemplate[y * trackTemplateW + x]);
                    }
                }
                if (score < bestScore) {
                    bestScore = score;
                    bestDx = dx;
                    bestDy = dy;
                }
            }
        }
        double meanDiff = bestScore / (double) ((trackTemplateW / 2) * (trackTemplateH / 2));
        if (meanDiff > 42) {
            long nowLost = System.currentTimeMillis();
            if (nowLost - lastTrackLostAt > 4000) {
                lastTrackLostAt = nowLost;
                setStatus("主体跟丢了，正在重新识别…");
                uiHandler.post(this::autoDetectSubject);
            }
            return;
        }
        if (bestDx == 0 && bestDy == 0) return;
        float shiftX = bestDx / (float) w;
        float shiftY = bestDy / (float) h;
        subjectRect[0] = clamp01f(subjectRect[0] + shiftX);
        subjectRect[2] = clamp01f(subjectRect[2] + shiftX);
        subjectRect[1] = clamp01f(subjectRect[1] + shiftY);
        subjectRect[3] = clamp01f(subjectRect[3] + shiftY);
        subjectBoxView.show(subjectRect[0], subjectRect[1], subjectRect[2], subjectRect[3]);
        long now = System.currentTimeMillis();
        if ((Math.abs(shiftX) > 0.02f || Math.abs(shiftY) > 0.02f)
                && now - lastTrackAfAt > 1800) {
            lastTrackAfAt = now;
            float ncx = (subjectRect[0] + subjectRect[2]) / 2f;
            float ncy = (subjectRect[1] + subjectRect[3]) / 2f;
            onTapSubject(ncx, ncy);
            setStatus("主体移动，已跟随并重新对焦");
        }
    }

    private static int clamp255int(int v) {
        return v < 0 ? 0 : Math.min(v, 255);
    }

    private static float clamp01f(float v) {
        return Math.max(0f, Math.min(1f, v));
    }

    private final Runnable trackingLoop = new Runnable() {
        @Override
        public void run() {
            try {
                trackSubjectOnce();
            } catch (Exception ignored) {
            }
            uiHandler.postDelayed(this, 650);
        }
    };

    private static int luminance(int c) {
        return (((c >> 16) & 0xFF) * 299 + ((c >> 8) & 0xFF) * 587 + (c & 0xFF) * 114) / 1000;
    }

    // ---------------------------------------------------------------
    // Stack capture
    // ---------------------------------------------------------------
    private void startStackCapture() {
        if (busy) return;
        if (!sessionReady) {
            toast("相机还没就绪，稍等一下");
            return;
        }
        if (maxDiopters <= 0) {
            toast("当前镜头不支持手动对焦，请换一个镜头");
            return;
        }
        double chosenMp = currentLens != null && currentLens.chosen != null
                ? currentLens.chosen.mp() : 12.0;
        long perFrame = (long) (chosenMp * 0.9 * 1024 * 1024);
        long outputBytes = currentLens != null && currentLens.chosen != null
                ? Stacker.estimateOutputBytes(currentLens.chosen.size.getWidth(),
                        currentLens.chosen.size.getHeight(), stackerOptions())
                : 70L * 1024 * 1024;
        long needBytes = frameCount() * perFrame + outputBytes
                + 30L * 1024 * 1024;
        long freeBytes = freeStorageBytes();
        if (freeBytes > 0 && freeBytes < needBytes) {
            toast("存储空间不足：约需 " + formatBytes(needBytes)
                    + "，仅剩 " + formatBytes(freeBytes) + "，请先清理缓存");
            setStatus("存储空间不足，已取消拍摄（约需 " + formatBytes(needBytes) + "）");
            return;
        }
        busy = true;
        shutterButton.setEnabled(false);
        getWindow().addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
        new Thread(this::runStackCapture, "stack-capture").start();
    }

    private long freeStorageBytes() {
        try {
            File dir = sessionsDir();
            //noinspection ResultOfMethodCallIgnored
            dir.mkdirs();
            StatFs stat = new StatFs(dir.getAbsolutePath());
            return stat.getAvailableBytes();
        } catch (Exception e) {
            return -1;
        }
    }

    private void runStackCapture() {
        try {
            float near;
            float far;
            int frames = frameCount();
            if (preciseMode) {
                near = Math.max(nearDiopters, farDiopters);
                far = Math.min(nearDiopters, farDiopters);
                if (near - far < 0.05f) {
                    throw new Exception("A/B 范围太小，请重新设定最近点和最远点");
                }
            } else {
                if (!subjectLocked || subjectDiopters <= 0) {
                    setStatus("自动对焦主体中…");
                    onTapSubjectUi(0.5f, 0.45f);
                    long deadline = System.currentTimeMillis() + 3500;
                    while (!subjectLocked && System.currentTimeMillis() < deadline) {
                        Thread.sleep(80);
                    }
                }
                float center = subjectDiopters > 0 ? subjectDiopters : maxDiopters * 0.7f;
                float half = DEPTH_HALF_SPAN[depthIndex];
                near = Math.min(maxDiopters, center + half);
                far = Math.max(0.05f, center - half);
                if (near - far < 0.2f) {
                    near = Math.min(maxDiopters, far + 0.4f);
                }
            }

            if (autoFrames) {
                // Denser brackets for deeper spans: about one frame per
                // 0.12 diopter, clamped to the supported range.
                frames = Math.max(10, Math.min(80,
                        Math.round((near - far) / 0.12f)));
                setStatus("自动张数：" + frames + " 张（按对焦范围计算）");
            }
            for (int s = startDelaySec; s > 0; s--) {
                final int sec = s;
                uiHandler.post(() -> counterText.setText(String.valueOf(sec)));
                setStatus("保持不动，" + sec + " 秒后开始拍摄");
                if (countdownBuzz) buzz(25);
                Thread.sleep(1000);
            }
            uiHandler.post(() -> counterText.setText(""));

            uiHandler.post(() -> {
                filmstripRow.removeAllViews();
                filmstripScroll.setVisibility(View.VISIBLE);
            });
            String stamp = new SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(new Date());
            File sessionDir = new File(getExternalFilesDir(Environment.DIRECTORY_PICTURES),
                    "MacroStack/session_" + stamp);
            //noinspection ResultOfMethodCallIgnored
            sessionDir.mkdirs();
            List<File> frameFiles = new ArrayList<>();

            // Settle exposure at near focus before locking AE/AWB.
            setFocusAndWait(near);
            Thread.sleep(500);
            // Extra settle until ISO stops swinging (AE converged).
            int isoBefore = lastIso;
            for (int wait = 0; wait < 6; wait++) {
                Thread.sleep(150);
                if (lastIso > 0 && Math.abs(lastIso - isoBefore)
                        <= Math.max(8, isoBefore / 8)) break;
                isoBefore = lastIso;
            }

            for (int i = 0; i < frames; i++) {
                float t = frames == 1 ? 0f : i / (float) (frames - 1);
                // Step distribution: near-dense (macro default), uniform,
                // or far-dense for subjects stretching away from camera.
                double exponent = focusDistribution == 1 ? 1.0
                        : focusDistribution == 2 ? 0.74 : 1.35;
                float eased = (float) Math.pow(t, exponent);
                float d = near + (far - near) * eased;
                final int shot = i + 1;
                final int framesFinal = frames;
                uiHandler.post(() -> counterText.setText(shot + "/" + framesFinal));
                setProgress("拍摄第 " + shot + "/" + frames + " 张（" + diopterLabel(d) + "）"
                        + (isSteady() ? " · 稳定" : " · 有晃动"), (int) (40f * i / frames));
                setFocusAndWait(d);
                if (steadyWait) waitSteady(1200);
                File frameFile = new File(sessionDir,
                        String.format(Locale.US, "frame_%02d.jpg", shot));
                captureStill(frameFile, d);
                frameFiles.add(frameFile);
                if (i == 0) recordActualCaptureSize(frameFile);
                addFilmstripThumb(frameFile);
            }
            uiHandler.post(() -> counterText.setText(""));
            buzz(60);
            lastSingleFile = frameFiles.isEmpty() ? null
                    : frameFiles.get(frameFiles.size() / 2);
            setStatus("拍摄完成，正在合成高清照片…");
            File merged = new File(sessionDir,
                    "stacked_" + stamp + outputExtension());
            Stacker.Result result;
            try {
                result = mergeHonest(frameFiles, merged, mergeProgress(40));
            } finally {
                hideStackingOverlay();
            }
            hideProgress();
            publishResult(sessionDir, merged, result, frames);
        } catch (Exception e) {
            hideProgress();
            setUiState(UI_CAPTURE);
            setStatus("失败：" + e.getMessage());
        } finally {
            busy = false;
            if (torchOn) {
                torchOn = false;
                uiHandler.post(() -> styleChip(torchButton, false));
            }
            uiHandler.post(() -> {
                shutterButton.setEnabled(true);
                getWindow().clearFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
            });
            buzz(120);
            afState = preciseMode ? AfState.MANUAL
                    : (subjectLocked ? AfState.TAP : AfState.CONTINUOUS);
            updatePreview();
        }
    }

    /** Thumbnail with green focus-peaking edges for one captured frame. */
    private void addFilmstripThumb(File frameFile) {
        try {
            BitmapFactory.Options opts = new BitmapFactory.Options();
            opts.inSampleSize = 16;
            Bitmap bmp = BitmapFactory.decodeFile(frameFile.getAbsolutePath(), opts);
            if (bmp == null) return;
            int w = bmp.getWidth();
            int h = bmp.getHeight();
            int[] px = new int[w * h];
            bmp.getPixels(px, 0, w, 0, 0, w, h);
            for (int y = 1; y < h - 1; y++) {
                for (int x = 1; x < w - 1; x++) {
                    int gx = luminance(px[y * w + x + 1]) - luminance(px[y * w + x - 1]);
                    int gy = luminance(px[(y + 1) * w + x]) - luminance(px[(y - 1) * w + x]);
                    if (Math.abs(gx) + Math.abs(gy) > 60) {
                        px[y * w + x] = 0xFF00FF66;
                    }
                }
            }
            Bitmap thumb = Bitmap.createBitmap(px, w, h, Bitmap.Config.ARGB_8888);
            bmp.recycle();
            uiHandler.post(() -> {
                ImageView iv = new ImageView(this);
                iv.setImageBitmap(thumb);
                iv.setScaleType(ImageView.ScaleType.CENTER_CROP);
                LinearLayout.LayoutParams p = new LinearLayout.LayoutParams(dp(38), dp(50));
                p.leftMargin = dp(3);
                p.rightMargin = dp(3);
                iv.setLayoutParams(p);
                filmstripRow.addView(iv);
                filmstripScroll.post(() ->
                        filmstripScroll.fullScroll(View.FOCUS_RIGHT));
            });
        } catch (Exception ignored) {
        }
    }

    private Stacker.Progress mergeProgress(int basePercent) {
        cancelMerge = false;
        mergeEtaText = "";
        final long mergeStartAt = System.currentTimeMillis();
        uiHandler.post(() -> {
            applyBackdropBlur(stackingBackdrop);
            setUiState(UI_STACKING);
            stackingText.setText("准备合成…");
            stackingProgress.setProgress(0);
        });
        return new Stacker.Progress() {
            @Override
            public void onProgress(String message, int percent) {
                setProgress(message, basePercent + percent * (100 - basePercent) / 100);
                if (percent >= 8 && percent < 100) {
                    long elapsed = System.currentTimeMillis() - mergeStartAt;
                    long remainSec = Math.max(1,
                            elapsed * (100 - percent) / Math.max(1, percent) / 1000);
                    mergeEtaText = " · 约剩 " + remainSec + " 秒";
                } else {
                    mergeEtaText = "";
                }
                uiHandler.post(() -> stackingProgress.setProgress(percent));
            }

            @Override
            public void onHeatmap(Bitmap heatmap, int stacked, int total) {
                uiHandler.post(() -> {
                    heatmapImage.setImageBitmap(heatmap);
                    stackingText.setText("✦ 已合成 " + stacked + " / " + total + " 张" + mergeEtaText);
                });
            }

            @Override
            public boolean isCancelled() {
                return cancelMerge;
            }
        };
    }

    private void hideStackingOverlay() {
        // Panels stay hidden until the result page (or the failure
        // path returns to capture state); no flash of shooting UI.
        uiHandler.post(() -> stackingOverlay.setVisibility(View.GONE));
    }

    private void onTapSubjectUi(float nx, float ny) {
        uiHandler.post(() -> onTapSubject(nx, ny));
    }

    private void waitSteady(long timeoutMs) throws InterruptedException {
        long deadline = System.currentTimeMillis() + timeoutMs;
        while (!isSteady() && System.currentTimeMillis() < deadline) {
            Thread.sleep(50);
        }
    }

    private void setFocusAndWait(float diopters) throws InterruptedException {
        // Preview in manual focus at the target distance.
        try {
            CaptureRequest.Builder builder =
                    cameraDevice.createCaptureRequest(CameraDevice.TEMPLATE_PREVIEW);
            builder.addTarget(previewSurface);
            if (overlayEnabled() && yuvReader != null) builder.addTarget(yuvReader.getSurface());
            applyCommonSettings(builder, true, diopters);
            captureSession.setRepeatingRequest(builder.build(), previewCallback, cameraHandler);
        } catch (CameraAccessException | IllegalStateException ignored) {
        }
        Thread.sleep(200);
        long deadline = System.currentTimeMillis() + 800;
        while (lastLensState == CaptureResult.LENS_STATE_MOVING
                && System.currentTimeMillis() < deadline) {
            Thread.sleep(30);
        }
        Thread.sleep(60);
    }

    private void captureStill(File outFile, float diopters) throws Exception {
        CountDownLatch latch = new CountDownLatch(1);
        AtomicInteger error = new AtomicInteger(0);
        imageReader.setOnImageAvailableListener(reader -> {
            Image image = null;
            try {
                image = reader.acquireLatestImage();
                if (image == null) return;
                ByteBuffer buffer = image.getPlanes()[0].getBuffer();
                byte[] bytes = new byte[buffer.remaining()];
                buffer.get(bytes);
                try (FileOutputStream fos = new FileOutputStream(outFile)) {
                    fos.write(bytes);
                }
            } catch (Exception e) {
                error.set(1);
            } finally {
                if (image != null) image.close();
                latch.countDown();
            }
        }, cameraHandler);

        CaptureRequest.Builder builder =
                cameraDevice.createCaptureRequest(CameraDevice.TEMPLATE_STILL_CAPTURE);
        builder.addTarget(imageReader.getSurface());
        applyCommonSettings(builder, true, diopters);
        applyLowNoise(builder);
        setPixelMode(builder, sessionPixelMode);
        builder.set(CaptureRequest.JPEG_QUALITY,
                (byte) (jpegQuality100 ? 100 : 95));
        builder.set(CaptureRequest.JPEG_ORIENTATION, jpegOrientation());
        captureSession.capture(builder.build(), new CameraCaptureSession.CaptureCallback() {
            @Override
            public void onCaptureCompleted(CameraCaptureSession session,
                                           CaptureRequest request,
                                           TotalCaptureResult result) {
                if (Build.VERSION.SDK_INT >= 31) {
                    try {
                        Integer mode = result.get(CaptureResult.SENSOR_PIXEL_MODE);
                        if (mode != null) lastPixelModeActual = mode;
                    } catch (Exception ignored) {
                    }
                }
            }

            @Override
            public void onCaptureFailed(CameraCaptureSession session, CaptureRequest request,
                                        CaptureFailure failure) {
                error.set(2);
                latch.countDown();
            }
        }, cameraHandler);

        if (!latch.await(15, TimeUnit.SECONDS)) {
            throw new Exception("拍摄超时，请检查相机状态后重试");
        }
        if (error.get() != 0 || !outFile.exists() || outFile.length() == 0) {
            throw new Exception("单张拍摄失败（代码 " + error.get() + "）");
        }
    }

    /** Cap ISO by lengthening exposure: the single biggest clarity win
     *  for stacked macro (high-ISO noise destroys fine detail).
     *  v5.1 fixes: manual-sensor capability and ISO/exposure ranges are
     *  read from the logical parent when the physical sub-lens does not
     *  advertise them (the ultra-wide in the user's screenshot never
     *  got low-noise applied); AE lock is cleared when AE is off; the
     *  exposure cap is 1/2s and ISO is raised to match it instead of
     *  underexposing. The outcome is recorded in lowNoiseStatus for
     *  the diagnostics page and session record. */
    private void applyLowNoise(CaptureRequest.Builder builder) {
        if (!lowNoiseCapture) {
            lowNoiseStatus = "关（设置里未开启）";
            return;
        }
        if (currentLens == null) {
            lowNoiseStatus = "未生效：没有当前镜头";
            return;
        }
        if (lastIso <= 200 || lastExposureNs <= 0) {
            lowNoiseStatus = "无需压低（预览 ISO " + lastIso + "）";
            return;
        }
        CameraCharacteristics[] sources = {
                currentLens.characteristics,
                currentLens.logicalCharacteristics};
        boolean manualSensor = false;
        Range<Integer> isoRange = null;
        Range<Long> expRange = null;
        for (CameraCharacteristics cc : sources) {
            if (cc == null) continue;
            int[] caps = cc.get(
                    CameraCharacteristics.REQUEST_AVAILABLE_CAPABILITIES);
            if (caps != null) {
                for (int cap : caps) {
                    if (cap == CameraCharacteristics
                            .REQUEST_AVAILABLE_CAPABILITIES_MANUAL_SENSOR) {
                        manualSensor = true;
                    }
                }
            }
            if (isoRange == null) {
                isoRange = cc.get(
                        CameraCharacteristics.SENSOR_INFO_SENSITIVITY_RANGE);
            }
            if (expRange == null) {
                expRange = cc.get(
                        CameraCharacteristics.SENSOR_INFO_EXPOSURE_TIME_RANGE);
            }
        }
        if (!manualSensor || isoRange == null || expRange == null) {
            lowNoiseStatus = "未生效：厂商未向第三方开放手动传感器"
                    + "（manualSensor=" + manualSensor
                    + "，预览 ISO " + lastIso + " 将原样拍摄，噪点会偏重）";
            return;
        }
        long maxExpNs = Math.min(expRange.getUpper(), 500_000_000L); // 1/2s
        // ISO needed so exposure stays within the cap at same brightness.
        long isoForCap = (lastIso * lastExposureNs + maxExpNs - 1) / maxExpNs;
        int targetIso = (int) Math.max(160L, Math.min(lastIso, isoForCap));
        targetIso = Math.max(isoRange.getLower(),
                Math.min(isoRange.getUpper(), targetIso));
        long targetExp = lastExposureNs * lastIso / targetIso;
        targetExp = Math.max(expRange.getLower(),
                Math.min(maxExpNs, targetExp));
        builder.set(CaptureRequest.CONTROL_AE_MODE,
                CaptureRequest.CONTROL_AE_MODE_OFF);
        builder.set(CaptureRequest.CONTROL_AE_LOCK, false);
        builder.set(CaptureRequest.SENSOR_SENSITIVITY, targetIso);
        builder.set(CaptureRequest.SENSOR_EXPOSURE_TIME, targetExp);
        lowNoiseStatus = "已生效：ISO " + lastIso + "→" + targetIso
                + "，曝光约 1/" + Math.max(1, Math.round(1e9 / targetExp))
                + "s（每张请保持不动）";
    }

    private int jpegOrientation() {
        int rotation = getWindowManager().getDefaultDisplay().getRotation();
        int deviceDegrees;
        switch (rotation) {
            case Surface.ROTATION_90: deviceDegrees = 90; break;
            case Surface.ROTATION_180: deviceDegrees = 180; break;
            case Surface.ROTATION_270: deviceDegrees = 270; break;
            default: deviceDegrees = 0; break;
        }
        int sensor = currentLens != null ? currentLens.sensorOrientation : 90;
        return (sensor - deviceDegrees + 360) % 360;
    }

    // ---------------------------------------------------------------
    // Result / gallery / share
    // ---------------------------------------------------------------
    private String outputExtension() {
        return outputFormat == Stacker.FORMAT_TIFF16 ? ".tif"
                : outputFormat == Stacker.FORMAT_JPEG ? ".jpg" : ".png";
    }

    private String outputMime() {
        return outputFormat == Stacker.FORMAT_TIFF16 ? "image/tiff"
                : outputFormat == Stacker.FORMAT_JPEG ? "image/jpeg" : "image/png";
    }

    /** Merge with the user's output options; OOM is reported honestly,
     *  never by silently shrinking the photo. */
    private Stacker.Result mergeHonest(List<File> files, File merged,
                                       Stacker.Progress progress) throws Exception {
        try {
            return Stacker.merge(files, merged, stackerOptions(), progress);
        } catch (OutOfMemoryError oom) {
            System.gc();
            throw new Exception("内存不足，合成已停止（没有偷偷缩小图片）。"
                    + "请把输出长边调小一档，或关闭 2× 放大后重试；原片已保留");
        }
    }

    /** The truth about capture pixels comes from the saved frame itself. */
    private void recordActualCaptureSize(File frameFile) {
        try {
            BitmapFactory.Options opts = new BitmapFactory.Options();
            opts.inJustDecodeBounds = true;
            BitmapFactory.decodeFile(frameFile.getAbsolutePath(), opts);
            if (opts.outWidth > 0 && opts.outHeight > 0) {
                lastActualCaptureSize = new Size(opts.outWidth, opts.outHeight);
                updatePixelInfo();
                if (currentLens != null && currentLens.chosen != null) {
                    Size chosen = currentLens.chosen.size;
                    boolean same = (opts.outWidth == chosen.getWidth()
                            && opts.outHeight == chosen.getHeight())
                            || (opts.outWidth == chosen.getHeight()
                            && opts.outHeight == chosen.getWidth());
                    if (!same) {
                        setStatus("注意：选择 " + chosen.getWidth() + "×"
                                + chosen.getHeight() + "，实际拍到 "
                                + opts.outWidth + "×" + opts.outHeight
                                + "（厂商未开放所选像素，真实细节以实际为准）");
                    }
                }
            }
        } catch (Exception ignored) {
        }
    }

    /** Publish a finished stack: EXIF, gallery copies, result page.
     *  TIFF16 giants get a same-size viewable companion; the companion
     *  is what the gallery shows and what 分享 sends by default, the
     *  giant is inserted too (with real WIDTH/HEIGHT, never -1x-1)
     *  and shared via 分享巨图. PNG/JPEG behave as before. */
    private void publishResult(File sessionDir, File merged,
                               Stacker.Result result, int frames) {
        lastMergedFile = merged;
        lastViewFile = result.viewName != null && !result.viewName.isEmpty()
                ? new File(sessionDir, result.viewName) : null;
        if (lastViewFile != null && !lastViewFile.exists()) lastViewFile = null;
        writeExif(merged, frames, result.width, result.height);
        if (lastViewFile != null) {
            writeExif(lastViewFile, frames, result.width, result.height);
        }
        writeSessionInfo(sessionDir, merged, result, frames);
        Uri viewUri = null;
        Uri giantUri = null;
        try {
            if (lastViewFile != null) {
                viewUri = saveToGallery(lastViewFile, result.width, result.height);
            }
            giantUri = saveToGallery(merged, result.width, result.height);
        } catch (Exception galleryError) {
            setStatus("成品已保存在 App 目录，相册写入失败："
                    + galleryError.getMessage());
        }
        lastGiantUri = merged.getName().endsWith(".tif") ? giantUri : null;
        // Default share target: viewable companion when there is one.
        Uri shareUri = viewUri != null ? viewUri : giantUri;
        showResult(merged, shareUri, result, frames);
        setStatus("完成！" + result.width + "×" + result.height
                + (lastViewFile != null
                        ? " 巨图+可查看版已保存到相册" : " 已保存到相册"));
    }

    /** Plain-text session record next to the result, for later diagnosis. */
    private void writeSessionInfo(File sessionDir, File merged,
                                  Stacker.Result result, int frames) {
        try {
            StringBuilder sb = new StringBuilder();
            sb.append("微距堆栈 v5.1 会话记录\n");
            sb.append("时间 ").append(new SimpleDateFormat(
                    "yyyy-MM-dd HH:mm:ss", Locale.US).format(new Date())).append("\n");
            sb.append("手机 ").append(Build.MANUFACTURER).append(" ")
                    .append(Build.MODEL).append(" Android ")
                    .append(Build.VERSION.RELEASE).append("\n");
            if (currentLens != null) {
                sb.append("镜头 ").append(currentLens.detailLabel().replace("\n", " "))
                        .append(" id=").append(currentLens.id)
                        .append(" openId=").append(currentLens.openId)
                        .append(" physical=").append(currentLens.physicalId)
                        .append("\n");
                sb.append("传感器像素阵列 ").append(currentLens.sensorPixelArray)
                        .append(" 最高模式阵列 ")
                        .append(currentLens.maxSensorPixelArray)
                        .append(" 超高像素 ").append(currentLens.ultraHighRes)
                        .append("\n");
            }
            sb.append("选择拍摄 ").append(captureSize).append("\n");
            sb.append("实际拍摄 ").append(lastActualCaptureSize)
                    .append(" 像素模式回读 ").append(lastPixelModeActual)
                    .append(" 物理流 ").append(sessionPhysical).append("\n");
            sb.append("张数 ").append(frames).append(" 参与合成 ")
                    .append(result.framesUsed).append(" 剔除 ")
                    .append(result.framesDropped).append("\n");
            sb.append("输出 ").append(merged.getName()).append(" ")
                    .append(result.width).append("×").append(result.height)
                    .append(" ").append(formatBytes(result.fileBytes))
                    .append(" 格式 ").append(outputSummary())
                    .append(" 清晰覆盖 ").append(result.sharpCoverage)
                    .append("% 平均对齐偏移 ")
                    .append(String.format(Locale.US, "%.1fpx", result.alignMeanPx))
                    .append(" 合成耗时 ").append(result.mergeMillis / 1000)
                    .append("s\n");
            if (result.viewName != null && !result.viewName.isEmpty()) {
                sb.append("可查看版 ").append(result.viewName).append(" ")
                        .append(formatBytes(result.viewBytes))
                        .append("（同尺寸，相册可打开）\n");
            }
            sb.append("低噪拍摄 ").append(lowNoiseStatus).append("\n");
            sb.append(lensDiagText);
            try (FileOutputStream fos = new FileOutputStream(
                    new File(sessionDir, "session_info.txt"))) {
                fos.write(sb.toString().getBytes("UTF-8"));
            }
        } catch (Exception ignored) {
        }
    }

    private final Runnable flickerRunnable = new Runnable() {
        @Override
        public void run() {
            if (!flickerOn || resultOverlay.getVisibility() != View.VISIBLE) return;
            flickerShowSingle = !flickerShowSingle;
            File target = flickerShowSingle ? lastSingleFile
                    : (lastViewFile != null ? lastViewFile : lastMergedFile);
            if (target != null && target.exists()
                    && !target.getName().endsWith(".tif")) {
                Bitmap b = decodePreview(target);
                if (b != null) resultImage.setImageBitmap(b);
                resultInfo.setText(flickerShowSingle
                        ? "单张原片（闪烁对比中）" : "堆栈成品（闪烁对比中）");
            }
            uiHandler.postDelayed(this, 700);
        }
    };

    private void toggleFlicker(Button btn) {
        flickerOn = !flickerOn;
        styleChip(btn, flickerOn);
        if (flickerOn) {
            if (lastSingleFile == null) {
                flickerOn = false;
                styleChip(btn, false);
                toast("没有单张原片可对比");
                return;
            }
            uiHandler.post(flickerRunnable);
        } else {
            uiHandler.removeCallbacks(flickerRunnable);
            File showFile = lastViewFile != null ? lastViewFile : lastMergedFile;
            Bitmap b = decodePreview(showFile);
            if (b != null) resultImage.setImageBitmap(b);
            resultInfo.setText(resultInfoFull);
        }
    }

    /** Decode a preview bitmap capped near 2048px long edge, whatever
     *  the source size (giant PNGs must not OOM the result page). */
    private Bitmap decodePreview(File file) {
        if (file == null || !file.exists()
                || file.getName().endsWith(".tif")) return null;
        BitmapFactory.Options bounds = new BitmapFactory.Options();
        bounds.inJustDecodeBounds = true;
        BitmapFactory.decodeFile(file.getAbsolutePath(), bounds);
        int sample = 1;
        while (Math.max(bounds.outWidth, bounds.outHeight) / (sample * 2) >= 2048) {
            sample *= 2;
        }
        BitmapFactory.Options opts = new BitmapFactory.Options();
        opts.inSampleSize = sample;
        return BitmapFactory.decodeFile(file.getAbsolutePath(), opts);
    }

    private void showResult(File merged, Uri galleryUri, Stacker.Result result, int frames) {
        lastResultUri = galleryUri;
        lastMergedFile = merged;
        uiHandler.post(() -> {
            if (compareSlider != null) compareSlider.setProgress(0);
            if (resultSingleImage != null) resultSingleImage.setVisibility(View.GONE);
            applyBackdropBlur(resultBackdrop);
            resultScale = 1f;
            resultImage.setScaleX(1f);
            resultImage.setScaleY(1f);
            // Preview the viewable companion when the main file is a
            // TIFF giant (BitmapFactory cannot decode 16-bit TIFF);
            // it is the same stacked image at the same dimensions.
            File previewFile = lastViewFile != null ? lastViewFile : merged;
            Bitmap bmp = decodePreview(previewFile);
            if (bmp == null && lastSingleFile != null) {
                bmp = decodePreview(lastSingleFile);
            }
            if (bmp != null) resultImage.setImageBitmap(bmp);
            if (shareGiantBtn != null) {
                shareGiantBtn.setVisibility(
                        merged.getName().endsWith(".tif")
                                ? View.VISIBLE : View.GONE);
            }
            double mp = result.width * (double) result.height / 1_000_000.0;
            String extra = "";
            if (result.uselessFrames > 0) {
                extra += "\n有 " + result.uselessFrames + " 张几乎没贡献，下次可少拍几张";
            }
            if (result.edgeCoverage >= 45) {
                extra += "\n首尾帧占比 " + result.edgeCoverage
                        + "% 偏高，主体可能超出对焦范围，可加大景深档位";
            }
            if (result.depthName != null && !result.depthName.isEmpty()) {
                extra += "\n深度图已生成：" + result.depthName;
            }
            String actualNote = lastActualCaptureSize != null
                    ? "\n实际拍摄 " + lastActualCaptureSize.getWidth() + "×"
                            + lastActualCaptureSize.getHeight()
                    : "";
            String upscaleNote = result.upscale2x
                    ? "\n2× 放大输出：尺寸和文件变大，不产生新细节" : "";
            String tiffNote = "";
            if (merged.getName().endsWith(".tif")) {
                tiffNote = lastViewFile != null
                        ? "\n巨图 TIFF " + formatBytes(result.fileBytes)
                                + "（存档/后期用）+ 可查看版 "
                                + formatBytes(result.viewBytes)
                                + "（同尺寸，相册可打开，预览即此图）"
                        : "\nTIFF 巨图已保存；可查看版生成失败，"
                                + "相册可能无法预览巨图";
            }
            resultInfoFull = String.format(Locale.US,
                    "堆栈完成 · %d 张合成%s\n%d × %d（%.1f 百万像素）· %.1f MB\n清晰覆盖 %d%% · 对齐偏移 %.1fpx · 合成 %ds%s%s%s%s",
                    result.framesUsed,
                    result.framesDropped > 0
                            ? "（剔除异常帧 " + result.framesDropped + " 张）" : "",
                    result.width, result.height, mp,
                    result.fileBytes / 1048576.0, result.sharpCoverage,
                    result.alignMeanPx, result.mergeMillis / 1000,
                    actualNote, upscaleNote, tiffNote, extra);
            resultInfo.setText(resultInfoFull);
            resultOverlay.setAlpha(0f);
            setUiState(UI_RESULT);
            resultOverlay.animate().alpha(1f).setDuration(320).start();
        });
    }

    private void applyCompareSplit(int progress) {
        if (progress <= 0 || lastSingleFile == null || !lastSingleFile.exists()) {
            resultSingleImage.setVisibility(View.GONE);
            return;
        }
        if (resultSingleImage.getVisibility() != View.VISIBLE) {
            BitmapFactory.Options o = new BitmapFactory.Options();
            o.inSampleSize = 2;
            Bitmap b = BitmapFactory.decodeFile(lastSingleFile.getAbsolutePath(), o);
            if (b == null) return;
            resultSingleImage.setImageBitmap(b);
            resultSingleImage.setVisibility(View.VISIBLE);
        }
        int w = resultSingleImage.getWidth();
        int h = resultSingleImage.getHeight();
        if (w > 0 && h > 0) {
            resultSingleImage.setClipBounds(new Rect(0, 0, w * progress / 100, h));
        }
    }

    /** Delete this session's source frames, keep stacked/heatmap/depth. */
    private void deleteOriginalFrames() {
        if (lastMergedFile == null || lastMergedFile.getParentFile() == null) return;
        File dir = lastMergedFile.getParentFile();
        File[] children = dir.listFiles();
        if (children == null) return;
        long freed = 0;
        int count = 0;
        for (File child : children) {
            String name = child.getName();
            if (name.startsWith("frame_") || name.startsWith("import_")
                    || name.equals("single.jpg")) {
                freed += child.length();
                if (child.delete()) count++;
            }
        }
        if (count > 0) {
            lastSingleFile = null;
            compareSlider.setProgress(0);
            resultSingleImage.setVisibility(View.GONE);
            toast("已删除 " + count + " 张原片，释放 " + formatBytes(freed)
                    + "（巨图、可查看版和热力图保留）");
        } else {
            toast("没有可删除的原片");
        }
    }

    private void shareResult(boolean giant) {
        Uri uri = giant ? lastGiantUri : lastResultUri;
        if (uri == null) {
            toast(giant ? "没有可分享的巨图（历史照片请到相册 "
                    + "Pictures/MacroStack 分享）"
                    : "历史照片请到相册 Pictures/MacroStack 分享");
            return;
        }
        Intent intent = new Intent(Intent.ACTION_SEND);
        intent.setType(giant ? "image/tiff"
                : lastViewFile != null
                        ? (lastViewFile.getName().endsWith(".png")
                                ? "image/png" : "image/jpeg")
                        : outputMime());
        intent.putExtra(Intent.EXTRA_STREAM, uri);
        intent.addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION);
        startActivity(Intent.createChooser(intent,
                giant ? "分享 TIFF16 巨图" : "分享堆栈照片（可查看版）"));
    }

    private void writeExif(File file, int frames, int width, int height) {
        if (file.getName().endsWith(".tif")) return; // tags already embedded
        try {
            ExifInterface exif = new ExifInterface(file.getAbsolutePath());
            exif.setAttribute(ExifInterface.TAG_MAKE, Build.MANUFACTURER);
            exif.setAttribute(ExifInterface.TAG_MODEL, Build.MODEL);
            exif.setAttribute(ExifInterface.TAG_SOFTWARE, "微距堆栈 MacroStack");
            exif.setAttribute(ExifInterface.TAG_DATETIME,
                    new SimpleDateFormat("yyyy:MM:dd HH:mm:ss", Locale.US).format(new Date()));
            exif.setAttribute(ExifInterface.TAG_USER_COMMENT,
                    "Focus stack of " + frames + " frames");
            if (width > 0 && height > 0) {
                exif.setAttribute(ExifInterface.TAG_PIXEL_X_DIMENSION,
                        String.valueOf(width));
                exif.setAttribute(ExifInterface.TAG_PIXEL_Y_DIMENSION,
                        String.valueOf(height));
            }
            if (currentLens != null && currentLens.focalMm > 0) {
                exif.setAttribute(ExifInterface.TAG_FOCAL_LENGTH,
                        String.format(Locale.US, "%d/100", Math.round(currentLens.focalMm * 100)));
            }
            exif.saveAttributes();
        } catch (Exception ignored) {
        }
    }

    private Uri saveToGallery(File file, int width, int height) throws Exception {
        ContentValues values = new ContentValues();
        values.put(MediaStore.Images.Media.DISPLAY_NAME, file.getName());
        values.put(MediaStore.Images.Media.MIME_TYPE,
                file.getName().endsWith(".png") ? "image/png"
                        : file.getName().endsWith(".tif") ? "image/tiff"
                        : "image/jpeg");
        // Real dimensions up front: without them the gallery showed
        // the TIFF giant as a black "-1 x -1" entry in v5.0.
        if (width > 0 && height > 0) {
            values.put(MediaStore.Images.Media.WIDTH, width);
            values.put(MediaStore.Images.Media.HEIGHT, height);
        }
        values.put(MediaStore.Images.Media.DATE_TAKEN,
                System.currentTimeMillis());
        values.put(MediaStore.Images.Media.SIZE, file.length());
        values.put(MediaStore.Images.Media.RELATIVE_PATH,
                Environment.DIRECTORY_PICTURES + "/MacroStack");
        values.put(MediaStore.Images.Media.IS_PENDING, 1);
        Uri uri = getContentResolver().insert(
                MediaStore.Images.Media.EXTERNAL_CONTENT_URI, values);
        if (uri == null) throw new Exception("无法写入相册");
        try (OutputStream out = getContentResolver().openOutputStream(uri);
             InputStream in = new FileInputStream(file)) {
            if (out == null) throw new Exception("无法写入相册");
            byte[] buf = new byte[262144];
            int n;
            while ((n = in.read(buf)) > 0) out.write(buf, 0, n);
        }
        values.clear();
        values.put(MediaStore.Images.Media.IS_PENDING, 0);
        if (width > 0 && height > 0) {
            values.put(MediaStore.Images.Media.WIDTH, width);
            values.put(MediaStore.Images.Media.HEIGHT, height);
        }
        values.put(MediaStore.Images.Media.SIZE, file.length());
        getContentResolver().update(uri, values, null, null);
        return uri;
    }

    // ---------------------------------------------------------------
    // Import + merge
    // ---------------------------------------------------------------
    /** Imported brackets merge best in shooting order: sort by EXIF
     *  capture time when available, else keep picker order. */
    private void sortByExifTime(List<File> files) {
        try {
            files.sort((a, b) -> Long.compare(exifTime(a), exifTime(b)));
        } catch (Exception ignored) {
        }
    }

    private long exifTime(File f) {
        try {
            ExifInterface exif = new ExifInterface(f.getAbsolutePath());
            String dt = exif.getAttribute(ExifInterface.TAG_DATETIME_ORIGINAL);
            if (dt == null) dt = exif.getAttribute(ExifInterface.TAG_DATETIME);
            if (dt != null) {
                return new SimpleDateFormat("yyyy:MM:dd HH:mm:ss", Locale.US)
                        .parse(dt).getTime();
            }
        } catch (Exception ignored) {
        }
        return f.lastModified();
    }

    private void pickImport() {
        if (busy) return;
        Intent intent = new Intent(Intent.ACTION_OPEN_DOCUMENT);
        intent.setType("image/*");
        intent.putExtra(Intent.EXTRA_ALLOW_MULTIPLE, true);
        intent.addCategory(Intent.CATEGORY_OPENABLE);
        startActivityForResult(intent, REQ_IMPORT);
    }

    @Override
    protected void onActivityResult(int requestCode, int resultCode, Intent data) {
        super.onActivityResult(requestCode, resultCode, data);
        if (requestCode != REQ_IMPORT || resultCode != RESULT_OK || data == null) return;
        List<Uri> uris = new ArrayList<>();
        if (data.getClipData() != null) {
            for (int i = 0; i < data.getClipData().getItemCount(); i++) {
                uris.add(data.getClipData().getItemAt(i).getUri());
            }
        } else if (data.getData() != null) {
            uris.add(data.getData());
        }
        if (uris.size() < 2) {
            toast("请至少选择 2 张照片");
            return;
        }
        if (busy) return;
        busy = true;
        shutterButton.setEnabled(false);
        getWindow().addFlags(WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
        new Thread(() -> {
            File importDir = null;
            try {
                String stamp = new SimpleDateFormat("yyyyMMdd_HHmmss", Locale.US).format(new Date());
                importDir = new File(getCacheDir(), "import_" + stamp);
                //noinspection ResultOfMethodCallIgnored
                importDir.mkdirs();
                List<File> files = new ArrayList<>();
                for (int i = 0; i < uris.size(); i++) {
                    File copy = new File(importDir,
                            String.format(Locale.US, "import_%02d.jpg", i + 1));
                    try (InputStream in = getContentResolver().openInputStream(uris.get(i));
                         OutputStream out = new FileOutputStream(copy)) {
                        if (in == null) throw new Exception("无法读取所选照片");
                        byte[] buf = new byte[262144];
                        int n;
                        while ((n = in.read(buf)) > 0) out.write(buf, 0, n);
                    }
                    files.add(copy);
                }
                // Persistent session dir (not cache) so compare/history
                // still work after the import copies are cleaned up.
                File sessionDir = new File(sessionsDir(), "import_" + stamp);
                //noinspection ResultOfMethodCallIgnored
                sessionDir.mkdirs();
                sortByExifTime(files);
                File merged = new File(sessionDir,
                        "stacked_" + stamp + outputExtension());
                Stacker.Result result;
                try {
                    result = mergeHonest(files, merged, mergeProgress(0));
                } finally {
                    hideStackingOverlay();
                }
                File singleCopy = new File(sessionDir, "single.jpg");
                try (InputStream in = new FileInputStream(files.get(files.size() / 2));
                     OutputStream out = new FileOutputStream(singleCopy)) {
                    byte[] buf = new byte[262144];
                    int n;
                    while ((n = in.read(buf)) > 0) out.write(buf, 0, n);
                }
                lastSingleFile = singleCopy;
                hideProgress();
                publishResult(sessionDir, merged, result, files.size());
            } catch (Exception e) {
                hideProgress();
                setUiState(UI_CAPTURE);
                setStatus("合成失败：" + e.getMessage());
            } finally {
                if (importDir != null) deleteRecursively(importDir);
                busy = false;
                uiHandler.post(() -> {
                    shutterButton.setEnabled(true);
                    getWindow().clearFlags(
                            WindowManager.LayoutParams.FLAG_KEEP_SCREEN_ON);
                });
            }
        }, "import-merge").start();
    }

    // ---------------------------------------------------------------
    // Cache cleanup
    // ---------------------------------------------------------------
    private long dirSize(File dir) {
        if (dir == null || !dir.exists()) return 0;
        if (dir.isFile()) return dir.length();
        long total = 0;
        File[] children = dir.listFiles();
        if (children != null) {
            for (File child : children) total += dirSize(child);
        }
        return total;
    }

    private void deleteRecursively(File file) {
        if (file == null || !file.exists()) return;
        if (file.isDirectory()) {
            File[] children = file.listFiles();
            if (children != null) {
                for (File child : children) deleteRecursively(child);
            }
        }
        //noinspection ResultOfMethodCallIgnored
        file.delete();
    }

    private File sessionsDir() {
        return new File(getExternalFilesDir(Environment.DIRECTORY_PICTURES), "MacroStack");
    }

    private long cacheBytes() {
        return dirSize(getCacheDir()) + dirSize(sessionsDir());
    }

    private String formatBytes(long bytes) {
        if (bytes < 1024) return bytes + " B";
        if (bytes < 1024 * 1024) return String.format(Locale.US, "%.0f KB", bytes / 1024.0);
        if (bytes < 1024L * 1024 * 1024) {
            return String.format(Locale.US, "%.1f MB", bytes / 1048576.0);
        }
        return String.format(Locale.US, "%.2f GB", bytes / 1073741824.0);
    }

    /** Past stacked results kept in session dirs, newest first. */
    private void showHistory() {
        List<File> results = new ArrayList<>();
        File base = sessionsDir();
        File[] sessions = base.listFiles();
        if (sessions != null) {
            for (File session : sessions) {
                File[] children = session.listFiles();
                if (children == null) continue;
                for (File child : children) {
                    String name = child.getName();
                    if (name.startsWith("stacked_")
                            && !name.contains("_view.")
                            && (name.endsWith(".png") || name.endsWith(".jpg")
                            || name.endsWith(".tif"))) {
                        results.add(child);
                    }
                }
            }
        }
        if (results.isEmpty()) {
            toast("还没有历史合成，先拍一组堆栈吧");
            return;
        }
        results.sort((a, b) -> Long.compare(b.lastModified(), a.lastModified()));
        String[] labels = new String[Math.min(results.size(), 30)];
        for (int i = 0; i < labels.length; i++) {
            File f = results.get(i);
            String dims = "";
            File dimsFile = f;
            if (f.getName().endsWith(".tif")) {
                File view = pairedViewFile(f);
                if (view != null) dimsFile = view;
            }
            if (!dimsFile.getName().endsWith(".tif")) {
                BitmapFactory.Options o = new BitmapFactory.Options();
                o.inJustDecodeBounds = true;
                BitmapFactory.decodeFile(dimsFile.getAbsolutePath(), o);
                if (o.outWidth > 0) dims = " · " + o.outWidth + "×" + o.outHeight;
            }
            labels[i] = new SimpleDateFormat("MM-dd HH:mm", Locale.US)
                    .format(new Date(f.lastModified()))
                    + " · " + formatBytes(f.length()) + dims + " · " + f.getName();
        }
        new AlertDialog.Builder(this)
                .setTitle("历史合成（" + results.size() + " 张）")
                .setItems(labels, (dialog, which) -> openHistoryResult(results.get(which)))
                .setNegativeButton("取消", null)
                .show();
    }

    /** The *_view.jpg/png companion paired with a TIFF giant, if any. */
    private File pairedViewFile(File merged) {
        if (merged == null || merged.getParentFile() == null
                || !merged.getName().endsWith(".tif")) return null;
        String base = merged.getName().replaceFirst("\\.[^.]+$", "");
        File jpg = new File(merged.getParentFile(), base + "_view.jpg");
        if (jpg.exists()) return jpg;
        File png = new File(merged.getParentFile(), base + "_view.png");
        return png.exists() ? png : null;
    }

    private void openHistoryResult(File merged) {
        lastMergedFile = merged;
        lastViewFile = pairedViewFile(merged);
        lastResultUri = null;
        lastGiantUri = null;
        File dir = merged.getParentFile();
        lastSingleFile = null;
        if (dir != null) {
            File single = new File(dir, "single.jpg");
            if (single.exists()) {
                lastSingleFile = single;
            } else {
                File[] children = dir.listFiles();
                if (children != null) {
                    List<File> frames = new ArrayList<>();
                    for (File child : children) {
                        if (child.getName().startsWith("frame_")) frames.add(child);
                    }
                    frames.sort((a, b) -> a.getName().compareTo(b.getName()));
                    if (!frames.isEmpty()) {
                        lastSingleFile = frames.get(frames.size() / 2);
                    }
                }
            }
        }
        if (compareSlider != null) compareSlider.setProgress(0);
        if (resultSingleImage != null) resultSingleImage.setVisibility(View.GONE);
        File previewFile = lastViewFile != null ? lastViewFile : merged;
        Bitmap bmp = decodePreview(previewFile);
        if (bmp == null && lastSingleFile != null) {
            bmp = decodePreview(lastSingleFile);
        }
        if (bmp != null) resultImage.setImageBitmap(bmp);
        if (shareGiantBtn != null) {
            shareGiantBtn.setVisibility(merged.getName().endsWith(".tif")
                    ? View.VISIBLE : View.GONE);
        }
        resultInfoFull = "历史合成 · " + merged.getName() + "\n"
                + (merged.getName().endsWith(".tif")
                        ? "巨图 TIFF " + formatBytes(merged.length())
                                + (lastViewFile != null
                                        ? " + 可查看版 "
                                                + formatBytes(lastViewFile.length())
                                                + "（预览即此图）"
                                        : "（无可查看版，相册可能无法预览）")
                        : formatBytes(merged.length()))
                + (lastSingleFile != null ? " · 可拖滑杆与单张对比" : " · 原片已清理");
        resultInfo.setText(resultInfoFull);
        setUiState(UI_RESULT);
    }

    private void confirmClearCache() {
        if (busy) {
            toast("拍摄/合成中不能清理缓存");
            return;
        }
        long bytes = cacheBytes();
        new AlertDialog.Builder(this)
                .setTitle("清理缓存")
                .setMessage("将删除堆栈原片和临时文件，共 " + formatBytes(bytes)
                        + "。\n相册 Pictures/MacroStack 里的合成成品不会被删除。")
                .setPositiveButton("清理", (dialog, which) -> {
                    new Thread(() -> {
                        File[] cacheChildren = getCacheDir().listFiles();
                        if (cacheChildren != null) {
                            for (File child : cacheChildren) deleteRecursively(child);
                        }
                        deleteRecursively(sessionsDir());
                        uiHandler.post(() -> {
                            toast("已清理 " + formatBytes(bytes));
                            setStatus("缓存已清理（" + formatBytes(bytes) + "）");
                        });
                    }, "clear-cache").start();
                })
                .setNegativeButton("取消", null)
                .show();
    }

    // ---------------------------------------------------------------
    // Settings sheet
    // ---------------------------------------------------------------
    private void showSettings() {
        ScrollView scroll = new ScrollView(this);
        scroll.setBackground(glassBackground(dp(24)));
        LinearLayout layout = new LinearLayout(this);
        layout.setOrientation(LinearLayout.VERTICAL);
        layout.setPadding(dp(20), dp(10), dp(20), dp(10));
        scroll.addView(layout);

        TextView framesLabel = text("", 14, Color.WHITE);
        layout.addView(framesLabel);
        SeekBar framesBar = new SeekBar(this);
        framesBar.setMax(70); // 10..80
        framesBar.setProgress(frameCount() - 10);
        Runnable updateFrames = () -> framesLabel.setText(
                "拍摄张数：" + (framesBar.getProgress() + 10) + " 张（越多景深越深，耗时越长）");
        updateFrames.run();
        framesBar.setOnSeekBarChangeListener(new SeekBar.OnSeekBarChangeListener() {
            @Override
            public void onProgressChanged(SeekBar bar, int progress, boolean fromUser) {
                updateFrames.run();
            }

            @Override public void onStartTrackingTouch(SeekBar bar) {}
            @Override public void onStopTrackingTouch(SeekBar bar) {}
        });
        layout.addView(framesBar);

        layout.addView(settingsLabel("合成输出分辨率（长边）"));
        LinearLayout edgeRow = new LinearLayout(this);
        int[] edges = {3072, 4096, 6144, 8192, 16384};
        String[] edgeLabels = {"3072", "4096", "6144", "8192", "原尺寸"};
        List<Button> edgeButtons = new ArrayList<>();
        for (int i = 0; i < edges.length; i++) {
            Button b = chipButton(edgeLabels[i]);
            b.setTextColor(Color.WHITE);
            final int edge = edges[i];
            b.setOnClickListener(v -> {
                outputLongEdge = edge;
                for (Button other : edgeButtons) {
                    other.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
                }
                b.setBackground(rounded(ORANGE, dp(18)));
                b.setTextColor(Color.WHITE);
            });
            if (edge == outputLongEdge) {
                b.setBackground(rounded(ORANGE, dp(18)));
                b.setTextColor(Color.WHITE);
            } else {
                b.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
            }
            edgeButtons.add(b);
            edgeRow.addView(b, weightParams());
        }
        layout.addView(edgeRow);
        layout.addView(text("4096 约 1250 万像素；原尺寸按实际拍摄像素输出，"
                + "不会偷偷缩小，内存不足会明确提示。", 12, TEXT_DIM));

        layout.addView(settingsLabel("镜头与拍摄像素（逐个镜头可选）"));
        Button lensPixelBtn = chipButton(currentLens != null
                ? currentLens.typeName + " "
                        + String.format(Locale.US, "%.1fmm", currentLens.focalMm)
                        + " · 选择 "
                        + (currentLens.chosen != null
                                ? currentLens.chosen.size.getWidth() + "×"
                                        + currentLens.chosen.size.getHeight()
                                        + String.format(Locale.US, "（%.1fMP）",
                                                currentLens.chosen.mp())
                                : "未知")
                        + " ›"
                : "选择镜头像素 ›");
        lensPixelBtn.setTextColor(Color.WHITE);
        lensPixelBtn.setBackground(glassChip(true));
        lensPixelBtn.setOnClickListener(v -> showLensPixelPicker());
        layout.addView(lensPixelBtn);
        layout.addView(text("每个镜头最高多少像素、最近对焦、是否支持手动对焦"
                + "都在里面；实际拍到多少以主界面「实际拍摄」为准。",
                12, TEXT_DIM));

        layout.addView(settingsLabel("开始延时（防手抖）"));
        LinearLayout delayRow = new LinearLayout(this);
        int[] delays = {0, 2, 5};
        List<Button> delayButtons = new ArrayList<>();
        for (int delay : delays) {
            Button b = chipButton(delay + " 秒");
            b.setTextColor(Color.WHITE);
            b.setOnClickListener(v -> {
                startDelaySec = delay;
                for (Button other : delayButtons) {
                    other.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
                    other.setTextColor(Color.WHITE);
                }
                b.setBackground(rounded(ORANGE, dp(18)));
                b.setTextColor(Color.WHITE);
            });
            if (delay == startDelaySec) {
                b.setBackground(rounded(ORANGE, dp(18)));
                b.setTextColor(Color.WHITE);
            } else {
                b.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
            }
            delayButtons.add(b);
            delayRow.addView(b, weightParams());
        }
        layout.addView(delayRow);

        Button peakingBtn = chipButton("峰值对焦（绿色描边显示清晰区域）：" + (peakingEnabled ? "开" : "关"));
        peakingBtn.setTextColor(Color.WHITE);
        peakingBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        peakingBtn.setOnClickListener(v -> {
            peakingEnabled = !peakingEnabled;
            peakingBtn.setText("峰值对焦（绿色描边显示清晰区域）：" + (peakingEnabled ? "开" : "关"));
            if (!peakingEnabled) peakingView.setImageBitmap(null);
            reopenCamera();
        });
        layout.addView(peakingBtn);

        Button histBtn = chipButton("直方图+过曝警告：" + (histogramEnabled ? "开" : "关"));
        histBtn.setTextColor(Color.WHITE);
        histBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        histBtn.setOnClickListener(v -> {
            histogramEnabled = !histogramEnabled;
            histBtn.setText("直方图+过曝警告：" + (histogramEnabled ? "开" : "关"));
            histogramView.setVisibility(histogramEnabled ? View.VISIBLE : View.GONE);
        });
        layout.addView(histBtn);

        String[] sensLabels = {"低", "中", "高"};
        Button sensBtn = chipButton("峰值灵敏度：" + sensLabels[peakingSensitivity]
                + "（高=描边更多，低=只标最锐处）");
        sensBtn.setTextColor(Color.WHITE);
        sensBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        sensBtn.setOnClickListener(v -> {
            peakingSensitivity = (peakingSensitivity + 1) % 3;
            sensBtn.setText("峰值灵敏度：" + sensLabels[peakingSensitivity]
                    + "（高=描边更多，低=只标最锐处）");
        });
        layout.addView(sensBtn);

        Button zebraBtn = chipButton("过曝斑马纹（红斜纹标死白区域）："
                + (zebraEnabled ? "开" : "关"));
        zebraBtn.setTextColor(Color.WHITE);
        zebraBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        zebraBtn.setOnClickListener(v -> {
            zebraEnabled = !zebraEnabled;
            zebraBtn.setText("过曝斑马纹（红斜纹标死白区域）："
                    + (zebraEnabled ? "开" : "关"));
            if (!overlayEnabled()) peakingView.setImageBitmap(null);
            reopenCamera();
        });
        layout.addView(zebraBtn);

        String[] distLabels = {"近处密（微距推荐）", "均匀", "远处密"};
        Button distBtn = chipButton("对焦步进分布：" + distLabels[focusDistribution]);
        distBtn.setTextColor(Color.WHITE);
        distBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        distBtn.setOnClickListener(v -> {
            focusDistribution = (focusDistribution + 1) % 3;
            distBtn.setText("对焦步进分布：" + distLabels[focusDistribution]);
        });
        layout.addView(distBtn);

        Button steadyBtn = chipButton("等手机稳定再拍每一张：" + (steadyWait ? "开" : "关"));
        steadyBtn.setTextColor(Color.WHITE);
        steadyBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        steadyBtn.setOnClickListener(v -> {
            steadyWait = !steadyWait;
            steadyBtn.setText("等手机稳定再拍每一张：" + (steadyWait ? "开" : "关"));
        });
        layout.addView(steadyBtn);

        String[] gridLabels = {"关", "三分线", "三分线+中心十字", "黄金分割"};
        Button gridBtn = chipButton("构图网格：" + gridLabels[gridMode]);
        gridBtn.setTextColor(Color.WHITE);
        gridBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        gridBtn.setOnClickListener(v -> {
            gridMode = (gridMode + 1) % 4;
            gridEnabled = gridMode > 0;
            gridBtn.setText("构图网格：" + gridLabels[gridMode]);
            gridView.setVisibility(gridMode > 0 ? View.VISIBLE : View.GONE);
            gridView.invalidate();
        });
        layout.addView(gridBtn);

        layout.addView(settingsLabel("曝光补偿（画面太暗往右，太亮往左）"));
        SeekBar evBar = new SeekBar(this);
        evBar.setMax(12); // -6..+6 steps
        evBar.setProgress(exposureCompensation + 6);
        evBar.setOnSeekBarChangeListener(new SeekBar.OnSeekBarChangeListener() {
            @Override
            public void onProgressChanged(SeekBar bar, int progress, boolean fromUser) {
                exposureCompensation = progress - 6;
                if (fromUser) updatePreview();
            }
            @Override public void onStartTrackingTouch(SeekBar bar) {}
            @Override public void onStopTrackingTouch(SeekBar bar) {}
        });
        layout.addView(evBar);

        Button formatBtn = chipButton("");
        formatBtn.setTextColor(Color.WHITE);
        formatBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        Runnable updateFormatBtn = () -> formatBtn.setText("合成格式："
                + (outputFormat == Stacker.FORMAT_TIFF16
                        ? "TIFF16 巨图（约 " + outputSummary() + "）"
                        : outputFormat == Stacker.FORMAT_JPEG
                                ? "JPEG 最高质量" : "PNG 无损（默认）")
                + "（点按切换）");
        updateFormatBtn.run();
        formatBtn.setOnClickListener(v -> {
            outputFormat = outputFormat == Stacker.FORMAT_PNG
                    ? Stacker.FORMAT_TIFF16
                    : outputFormat == Stacker.FORMAT_TIFF16
                            ? Stacker.FORMAT_JPEG : Stacker.FORMAT_PNG;
            outputPng = outputFormat == Stacker.FORMAT_PNG;
            updateFormatBtn.run();
            updatePixelInfo();
        });
        layout.addView(formatBtn);
        layout.addView(text("巨图说明：TIFF16 每像素 6 字节，44MP≈265MB、"
                + "50MP≈300MB；文件大小取决于实际拍摄像素。"
                + "每次合成还会同尺寸生成 *_view.jpg 可查看版，"
                + "相册里打开和分享默认用它，巨图用于存档/后期。"
                + "2× 放大让尺寸和文件变大，但不产生新细节。",
                12, TEXT_DIM));

        Button upscaleBtn = chipButton("2× 放大输出（尺寸翻倍，不产生新细节）："
                + (upscale2x ? "开" : "关"));
        upscaleBtn.setTextColor(Color.WHITE);
        upscaleBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        upscaleBtn.setOnClickListener(v -> {
            upscale2x = !upscale2x;
            upscaleBtn.setText("2× 放大输出（尺寸翻倍，不产生新细节）："
                    + (upscale2x ? "开" : "关"));
            updateFormatBtn.run();
            updatePixelInfo();
        });
        layout.addView(upscaleBtn);

        String[] sharpenLabels = {"弱（自然）", "中（推荐）", "强（锐利）"};
        Button sharpenBtn = chipButton("合成精细锐化：" + sharpenLabels[sharpenLevel]);
        sharpenBtn.setTextColor(Color.WHITE);
        sharpenBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        sharpenBtn.setOnClickListener(v -> {
            sharpenLevel = (sharpenLevel + 1) % 3;
            sharpenBtn.setText("合成精细锐化：" + sharpenLabels[sharpenLevel]);
        });
        layout.addView(sharpenBtn);

        Button linearBtn = chipButton("线性光合成（高光过渡更自然）："
                + (linearBlendEnabled ? "开" : "关"));
        linearBtn.setTextColor(Color.WHITE);
        linearBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        linearBtn.setOnClickListener(v -> {
            linearBlendEnabled = !linearBlendEnabled;
            linearBtn.setText("线性光合成（高光过渡更自然）："
                    + (linearBlendEnabled ? "开" : "关"));
        });
        layout.addView(linearBtn);

        Button vibranceBtn = chipButton("自然增艳（淡色更鲜活）："
                + (vibranceEnabled ? "开" : "关"));
        vibranceBtn.setTextColor(Color.WHITE);
        vibranceBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        vibranceBtn.setOnClickListener(v -> {
            vibranceEnabled = !vibranceEnabled;
            vibranceBtn.setText("自然增艳（淡色更鲜活）："
                    + (vibranceEnabled ? "开" : "关"));
        });
        layout.addView(vibranceBtn);

        String[] peakColorLabels = {"绿色", "红色", "白色"};
        Button peakColorBtn = chipButton("峰值描边颜色：" + peakColorLabels[peakingColor]);
        peakColorBtn.setTextColor(Color.WHITE);
        peakColorBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        peakColorBtn.setOnClickListener(v -> {
            peakingColor = (peakingColor + 1) % 3;
            peakColorBtn.setText("峰值描边颜色：" + peakColorLabels[peakingColor]);
        });
        layout.addView(peakColorBtn);

        Button loupeBtn = chipButton("点选放大镜倍率：" + loupeZoom + "×");
        loupeBtn.setTextColor(Color.WHITE);
        loupeBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        loupeBtn.setOnClickListener(v -> {
            loupeZoom = loupeZoom >= 4 ? 2 : loupeZoom + 1;
            loupeBtn.setText("点选放大镜倍率：" + loupeZoom + "×");
        });
        layout.addView(loupeBtn);

        Button autoFramesBtn = chipButton("自动张数（按对焦范围计算）："
                + (autoFrames ? "开" : "关"));
        autoFramesBtn.setTextColor(Color.WHITE);
        autoFramesBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        autoFramesBtn.setOnClickListener(v -> {
            autoFrames = !autoFrames;
            autoFramesBtn.setText("自动张数（按对焦范围计算）："
                    + (autoFrames ? "开" : "关"));
        });
        layout.addView(autoFramesBtn);

        Button jpegQBtn = chipButton("原片 JPEG 质量：" + (jpegQuality100
                ? "100（最高，文件更大）" : "95"));
        jpegQBtn.setTextColor(Color.WHITE);
        jpegQBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        jpegQBtn.setOnClickListener(v -> {
            jpegQuality100 = !jpegQuality100;
            jpegQBtn.setText("原片 JPEG 质量：" + (jpegQuality100
                    ? "100（最高，文件更大）" : "95"));
        });
        layout.addView(jpegQBtn);

        Button buzzBtn = chipButton("倒计时震动提示：" + (countdownBuzz ? "开" : "关"));
        buzzBtn.setTextColor(Color.WHITE);
        buzzBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        buzzBtn.setOnClickListener(v -> {
            countdownBuzz = !countdownBuzz;
            buzzBtn.setText("倒计时震动提示：" + (countdownBuzz ? "开" : "关"));
        });
        layout.addView(buzzBtn);

        Button lowNoiseBtn = chipButton("低噪拍摄（压低 ISO、延长曝光）：" + (lowNoiseCapture ? "开" : "关"));
        lowNoiseBtn.setTextColor(Color.WHITE);
        lowNoiseBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        lowNoiseBtn.setOnClickListener(v -> {
            lowNoiseCapture = !lowNoiseCapture;
            lowNoiseBtn.setText("低噪拍摄（压低 ISO、延长曝光）：" + (lowNoiseCapture ? "开" : "关"));
        });
        layout.addView(lowNoiseBtn);

        Button historyBtn = chipButton("历史合成（查看以前的堆栈成品）");
        historyBtn.setTextColor(Color.WHITE);
        historyBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        historyBtn.setOnClickListener(v -> showHistory());
        layout.addView(historyBtn);

        Button clearBtn = chipButton("清理缓存（当前 " + formatBytes(cacheBytes()) + "）");
        clearBtn.setTextColor(Color.WHITE);
        clearBtn.setBackground(rounded(Color.rgb(200, 60, 50), dp(18)));
        clearBtn.setOnClickListener(v -> confirmClearCache());
        layout.addView(clearBtn);

        StringBuilder diagSb = new StringBuilder();
        diagSb.append("手机 ").append(Build.MANUFACTURER).append(" ")
                .append(Build.MODEL).append(" · Android ")
                .append(Build.VERSION.RELEASE).append("\n");
        for (LensInfo l : lenses) {
            diagSb.append(l == currentLens ? "● " : "○ ")
                    .append(l.detailLabel().replace("\n", " "))
                    .append(" · id ").append(l.id)
                    .append(l.physicalId != null ? "（物理）" : "")
                    .append(" · 传感器阵列 ").append(l.sensorPixelArray)
                    .append(l.maxSensorPixelArray != null
                            ? " · 最高模式阵列 " + l.maxSensorPixelArray : "")
                    .append(" · 超高像素 ").append(l.ultraHighRes ? "支持" : "未开放")
                    .append(" · 手动传感器 ").append(l.manualSensor ? "支持" : "未开放")
                    .append("\n");
        }
        diagSb.append(lensDiagText);
        diagSb.append("低噪拍摄 ").append(lowNoiseStatus)
                .append(" · 当前预览 ISO ").append(lastIso)
                .append(" 曝光ns ").append(lastExposureNs).append("\n");
        diagSb.append("实际拍摄 ").append(lastActualCaptureSize)
                .append(" · 像素模式回读 ").append(lastPixelModeActual)
                .append(" · 物理流 ").append(sessionPhysical)
                .append("\n输出 ").append(outputSummary())
                .append(" · 长边 ").append(outputLongEdge).append("px")
                .append("\n异常时把这一页截图或点「复制诊断」发给 Muse 即可定位。");
        lastDiagText = diagSb.toString();
        TextView diagView = text(lastDiagText, 12, TEXT_DIM);
        diagView.setPadding(0, dp(14), 0, 0);
        layout.addView(diagView);

        Button copyDiagBtn = chipButton("复制诊断信息");
        copyDiagBtn.setTextColor(Color.WHITE);
        copyDiagBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        copyDiagBtn.setOnClickListener(v -> {
            ClipboardManager cm = (ClipboardManager)
                    getSystemService(CLIPBOARD_SERVICE);
            if (cm != null) {
                cm.setPrimaryClip(ClipData.newPlainText("macrostack-diag",
                        lastDiagText));
                toast("诊断信息已复制");
            }
        });
        layout.addView(copyDiagBtn);

        Button aboutBtn = chipButton("关于 v5.1 · 本次更新");
        aboutBtn.setTextColor(Color.WHITE);
        aboutBtn.setBackground(rounded(Color.argb(120, 70, 82, 98), dp(18)));
        aboutBtn.setOnClickListener(v -> new AlertDialog.Builder(this)
                .setTitle("微距堆栈 v5.1")
                .setMessage("v5.1 紧急修复：\n"
                        + "· TIFF 巨图同时生成同尺寸可查看版，"
                        + "相册能打开、分享默认发可查看版\n"
                        + "· 拍摄/合成/结果三页互斥显示，界面不再重叠\n"
                        + "· 镜头枚举查漏：全部后置镜头（含主摄）"
                        + "紧凑芯片一排显示，诊断列出每个 cameraId\n"
                        + "· 变焦有效像素过低时提醒；低噪拍摄修复\n\n"
                        + "真实细节取决于镜头实际开放的像素，"
                        + "以「实际拍摄」显示为准。")
                .setPositiveButton("知道了", null)
                .show());
        layout.addView(aboutBtn);

        // Full-width, text-wrapping rows for direct settings buttons so
        // long labels are never truncated on narrow screens.
        for (int i = 0; i < layout.getChildCount(); i++) {
            View child = layout.getChildAt(i);
            if (child instanceof Button) {
                Button b = (Button) child;
                b.setSingleLine(false);
                LinearLayout.LayoutParams lp = new LinearLayout.LayoutParams(
                        ViewGroup.LayoutParams.MATCH_PARENT,
                        ViewGroup.LayoutParams.WRAP_CONTENT);
                lp.topMargin = dp(6);
                lp.bottomMargin = dp(2);
                b.setLayoutParams(lp);
                b.setMinHeight(dp(44));
                b.setPadding(dp(12), dp(8), dp(12), dp(8));
            }
        }
        new AlertDialog.Builder(this)
                .setTitle("设置")
                .setView(scroll)
                .setPositiveButton("完成", (dialog, which) -> {
                    int chosen = framesBar.getProgress() + 10;
                    manualFrames = chosen == DEPTH_FRAMES[depthIndex] ? 0 : chosen;
                    saveSettings();
                    buildDepthButtons();
                    if (!busy) reopenCamera();
                })
                .show();
    }

    private TextView settingsLabel(String s) {
        TextView tv = text(s, 14, Color.WHITE);
        tv.setTypeface(android.graphics.Typeface.DEFAULT_BOLD);
        tv.setPadding(0, dp(16), 0, dp(6));
        return tv;
    }

    private void toast(String s) {
        Toast.makeText(this, s, Toast.LENGTH_LONG).show();
    }
}
