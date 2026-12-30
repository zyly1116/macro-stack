#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Public build script. Signing credentials are read from the environment;
# never commit a real keystore or password to this repository.
#
# Required:
#   KEYSTORE_PASS   Password for your own keystore (no default is provided)
# Optional:
#   KEYSTORE_FILE   Keystore path (default: ./macrostack.keystore)
#   KEY_ALIAS       Key alias (default: macrostack)
#   KEY_PASS        Key password (default: same as KEYSTORE_PASS)
#   ANDROID_HOME / ANDROID_SDK_ROOT
#                   Android SDK location (default: ~/Android/Sdk)
#   BUILD_TOOLS     build-tools directory (default: newest under the SDK)
#   ANDROID_JAR     android.jar path (default: newest platform under the SDK)
#   JAVA_HOME       JDK location (default: java/keytool/javac from PATH)

KEYSTORE_FILE="${KEYSTORE_FILE:-macrostack.keystore}"
KEY_ALIAS="${KEY_ALIAS:-macrostack}"
KEYSTORE_PASS="${KEYSTORE_PASS:-change-me}"
KEY_PASS="${KEY_PASS:-$KEYSTORE_PASS}"

if [ "$KEYSTORE_PASS" = "change-me" ]; then
  echo "ERROR: KEYSTORE_PASS is not set." >&2
  echo "Set a password for your own signing keystore first, for example:" >&2
  echo "  export KEYSTORE_PASS='your-own-password'" >&2
  echo "  ./build.sh" >&2
  echo "If $KEYSTORE_FILE does not exist, this script will generate one" >&2
  echo "with that password. Keep the keystore and password private." >&2
  exit 1
fi

SDK_ROOT="${ANDROID_HOME:-${ANDROID_SDK_ROOT:-$HOME/Android/Sdk}}"

if [ -n "${BUILD_TOOLS:-}" ]; then
  BT="$BUILD_TOOLS"
else
  BT="$(find "$SDK_ROOT/build-tools" -mindepth 1 -maxdepth 1 -type d 2>/dev/null | sort -V | tail -n 1 || true)"
fi

if [ -n "${ANDROID_JAR:-}" ]; then
  ANDROID_JAR_PATH="$ANDROID_JAR"
else
  ANDROID_JAR_PATH="$(find "$SDK_ROOT/platforms" -mindepth 2 -maxdepth 2 -name android.jar 2>/dev/null | sort -V | tail -n 1 || true)"
fi

if [ -z "${BT:-}" ] || [ ! -x "$BT/aapt2" ]; then
  echo "ERROR: Android SDK build-tools not found." >&2
  echo "Install build-tools with the SDK Manager, set ANDROID_HOME, or set BUILD_TOOLS." >&2
  exit 1
fi

if [ -z "${ANDROID_JAR_PATH:-}" ] || [ ! -f "$ANDROID_JAR_PATH" ]; then
  echo "ERROR: android.jar not found." >&2
  echo "Install an Android platform with the SDK Manager, set ANDROID_HOME, or set ANDROID_JAR." >&2
  exit 1
fi

if [ -n "${JAVA_HOME:-}" ]; then
  export PATH="$JAVA_HOME/bin:$PATH"
fi

for tool in java javac keytool zip; do
  if ! command -v "$tool" >/dev/null 2>&1; then
    echo "ERROR: required tool '$tool' was not found in PATH." >&2
    exit 1
  fi
done

APP=app
OUT=build
rm -rf "$OUT"
mkdir -p "$OUT/res" "$OUT/classes" "$OUT/dex"

echo "== aapt2 compile =="
"$BT/aapt2" compile --dir "$APP/res" -o "$OUT/res/compiled.zip"

echo "== aapt2 link =="
"$BT/aapt2" link \
  -I "$ANDROID_JAR_PATH" \
  --manifest "$APP/AndroidManifest.xml" \
  -o "$OUT/unsigned.apk" \
  "$OUT/res/compiled.zip"

echo "== javac =="
find "$APP/src" -name '*.java' > "$OUT/sources.txt"
javac --release 11 -encoding UTF-8 -cp "$ANDROID_JAR_PATH" -d "$OUT/classes" @"$OUT/sources.txt"

echo "== d8 =="
JAVA_TOOL_OPTIONS="-Xmx768m" "$BT/d8" \
  --lib "$ANDROID_JAR_PATH" \
  --min-api 30 \
  --output "$OUT/dex" \
  $(find "$OUT/classes" -name '*.class')

echo "== package =="
cp "$OUT/unsigned.apk" "$OUT/with-dex.apk"
(cd "$OUT/dex" && zip -q ../with-dex.apk classes.dex)
"$BT/zipalign" -f 4 "$OUT/with-dex.apk" "$OUT/aligned.apk"

if [ ! -f "$KEYSTORE_FILE" ]; then
  echo "== generate keystore =="
  keytool -genkeypair -keystore "$KEYSTORE_FILE" -alias "$KEY_ALIAS" \
    -keyalg RSA -keysize 2048 -validity 10000 \
    -storepass "$KEYSTORE_PASS" -keypass "$KEY_PASS" \
    -dname "CN=MacroStack, OU=Personal, O=MacroStack, L=Shanghai, C=CN"
fi

echo "== sign =="
JAVA_TOOL_OPTIONS="-Xmx512m" java -jar "$BT/lib/apksigner.jar" sign \
  --ks "$KEYSTORE_FILE" --ks-key-alias "$KEY_ALIAS" \
  --ks-pass "pass:$KEYSTORE_PASS" --key-pass "pass:$KEY_PASS" \
  --out "$OUT/macro-stack.apk" "$OUT/aligned.apk"

echo "== verify =="
JAVA_TOOL_OPTIONS="-Xmx512m" java -jar "$BT/lib/apksigner.jar" verify --verbose "$OUT/macro-stack.apk"
"$BT/aapt2" dump badging "$OUT/macro-stack.apk"
ls -lh "$OUT/macro-stack.apk"
