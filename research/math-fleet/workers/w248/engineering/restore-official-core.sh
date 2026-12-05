#!/usr/bin/env bash
# Restore the exact official Lean distribution used in W248 Core/Std checks.
set -euo pipefail
dest=${1:-/tmp/w247-stock}
release=lean-4.33.1-linux
expected=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
mkdir -p "$dest"
cd "$dest"
if ! test -f lean-release.tar.zst; then
  curl -fsSL --retry 3 --max-time 240 "https://github.com/leanprover/lean4/releases/download/v4.33.1/$release.tar.zst" -o lean-release.tar.zst.part
  printf '%s  %s\n' "$expected" lean-release.tar.zst.part | sha256sum -c -
  mv lean-release.tar.zst.part lean-release.tar.zst
fi
printf '%s  %s\n' "$expected" lean-release.tar.zst > release.sha256
sha256sum -c release.sha256
tar --zstd -tf lean-release.tar.zst > release.entries
rg -e '/bin/lean$' -e '/lib/lib(c\+\+|c\+\+abi|unwind|z)\.so' -e '/lib/lean/[^/]+\.so(\..*)?$' -e '/lib/lean/(Init|Std)(/[^ ]+)?\.(olean(\.(private|server))?|ir)$' release.entries > core.entries
tar --zstd -xf lean-release.tar.zst -T core.entries
printf '%s  %s\n' e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550 "$release/bin/lean" | sha256sum -c -
"$release/bin/lean" --version
