#!/usr/bin/env bash
set -euo pipefail

if [[ $# != 1 ]]; then
  echo "usage: bash replay.sh /path/to/pinned/formal-conjectures" >&2
  exit 2
fi
project=$(cd -- "$1" && pwd)
here=$(cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
slope_prefix=FleetResearch/W104/A401119
mkdir -p "$build/$slope_prefix"
mods=(MersenneIntervalCycle MersenneSlopes MersennePrincipalMinors MersenneCycleMinor
      MersenneDetRoots MersenneLinearColumns MersenneDetDegree MersenneSlopeImage MersenneCompleteSlopes)
direct=(FoldedMersenne SixFromSlopes NativeDirectTransfer NativeAllRuns NativeSigned
        MersenneInverseOrbitCore NativeRegisteredOrbit)

# The source checkout stores the original nine slope modules next to the native packet.
for name in "${mods[@]}"; do
  cp "$here/../$name.lean" "$build/$slope_prefix/$name.lean"
done
for name in "${direct[@]}"; do
  cp "$here/$name.lean" "$build/$name.lean"
done

if [[ -n ${LEAN_BIN:-} && -n ${MATHLIB_LEAN_PATH:-} ]]; then
  binary=$LEAN_BIN
  imports=$MATHLIB_LEAN_PATH
else
  binary=$(cd "$project" && lake env which lean)
  imports=$(cd "$project" && lake env printenv LEAN_PATH)
fi
export LEAN_PATH="$build:$imports"
cd "$build"
for name in "${mods[@]}"; do
  "$binary" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$slope_prefix/$name.olean" "$slope_prefix/$name.lean"
done
for name in "${direct[@]}"; do
  "$binary" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" 2>&1 | tee "$name.log"
done
echo "Compiled objects and axiom diagnostics: $build"
