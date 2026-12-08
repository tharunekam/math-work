#!/usr/bin/env bash
set -euo pipefail
dest="$1"
mkdir -p "$dest"
curl --fail --location --retry 3 https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst -o lean-release.tar.zst
echo '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  lean-release.tar.zst' | sha256sum -c -
tar --zstd -xf lean-release.tar.zst -C "$dest" --strip-components=1 --wildcards \
  '*/bin/lean' '*/lib/lean/*.so' '*/lib/lean/*.olean' '*/lib/lean/*.olean.server' \
  '*/lib/lean/Init*.olean.private' '*/lib/lean/Std*.olean.private' \
  '*/lib/lean/Init*.ir' '*/lib/lean/Std*.ir' \
  '*/lib/libc++*' '*/lib/libunwind*' '*/lib/libgcc_s*' '*/lib/libatomic*'
rm lean-release.tar.zst
"$dest/bin/lean" --version | grep '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
