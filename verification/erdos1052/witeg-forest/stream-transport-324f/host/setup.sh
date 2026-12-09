#!/usr/bin/env bash
set -euo pipefail
root="$RUNNER_TEMP/lean-4.33.1-linux"
url=https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst
archive="$RUNNER_TEMP/lean-table-4.33.1.tar.zst"
curl --fail --location --retry 3 --output "$archive" "$url"
echo "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  $archive" | sha256sum -c -
tar --zstd -xf "$archive" -C "$RUNNER_TEMP"
rm "$archive"
"$root/bin/lean" --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
echo "$root/bin" >> "$GITHUB_PATH"
