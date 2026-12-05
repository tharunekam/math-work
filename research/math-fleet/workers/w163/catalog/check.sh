#!/bin/bash
set -u
cd "$(dirname "$0")"
toolchain=${W163_LEAN_ROOT:-/workspace/scratch/09373218be96/lean-audit/installed-lean-4.33.1}
packages=${W163_PACKAGES:-/workspace/scratch/bb9ff2bb74fd/kernel/fc/.lake/packages}
dependencies=( "$packages"/*/.lake/build/lib/lean )
export LEAN_PATH="$(IFS=:; echo "${dependencies[*]}")"
"$toolchain/bin/lean" --version > lean-version.txt
before=$(sha256sum SignedTriples.lean)
"$toolchain/bin/lean" -j 1 SignedTriples.lean > lean.stdout 2> lean.stderr
status=$?
after=$(sha256sum SignedTriples.lean)
if [[ "$before" != "$after" ]]; then status=3; fi
if [[ "$status" == 0 ]] && ! grep -q "collision_cover_bound" lean.stdout; then status=4; fi
echo "$status" > lean.exit
sha256sum SignedTriples.lean lean.stdout lean.stderr lean-version.txt > sha256sums.txt
exit "$status"
