set -euo pipefail
asset="$RUNNER_TEMP/lean-4.33.1-linux.tar.zst"
curl -fsSL --retry 4 'https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst' -o "$asset"
echo "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  $asset" | sha256sum -c -
tar --zstd -xf "$asset" -C "$RUNNER_TEMP" --exclude='*.a' --exclude='lean-4.33.1-linux/src'
rm "$asset"
kernel="$RUNNER_TEMP/lean-4.33.1-linux/bin/lean"
"$kernel" --version | tee "$RUNNER_TEMP/version.txt"
grep -F '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' "$RUNNER_TEMP/version.txt"
echo "KERNEL=$kernel" >> "$GITHUB_ENV"
