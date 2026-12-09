#!/usr/bin/env bash
set -euo pipefail
archive="$RUNNER_TEMP/lean-4.33.1-linux.tar.zst"
curl --fail --location --retry 4 --output "$archive" https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
echo "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  $archive" | sha256sum -c -
tar --zstd -xf "$archive" -C "$RUNNER_TEMP"
native="$RUNNER_TEMP/lean-4.33.1-linux/bin"
"$native/lean" --version | grep '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
echo "$native" >> "$GITHUB_PATH"
