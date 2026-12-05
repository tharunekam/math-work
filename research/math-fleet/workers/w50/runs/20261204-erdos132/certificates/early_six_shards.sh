#!/usr/bin/env bash
set -euo pipefail
mode=$1
# The parents job intentionally checks only Lean-core imports, without a
# formal-conjectures checkout. The other two jobs must validate their checkout.
pinned_toolchain=leanprover/lean4:v4.33.1
project_toolchain="$GITHUB_WORKSPACE/formal/lean-toolchain"
case "$mode" in foundation|parents|assemble) ;; *) exit 2 ;; esac
if [[ -f "$project_toolchain" ]]; then
  actual_toolchain=$(tr -d '[:space:]' < "$project_toolchain")
  if [[ "$actual_toolchain" != "$pinned_toolchain" ]]; then
    echo "Wrong Lean toolchain: $actual_toolchain" >&2
    exit 1
  fi
elif [[ "$mode" != parents ]]; then
  echo "Missing formal checkout toolchain: $project_toolchain" >&2
  exit 1
fi
export ELAN_TOOLCHAIN="$pinned_toolchain"
packet="$GITHUB_WORKSPACE/evidence/research/math-fleet/workers/w50/runs/20261204-erdos132"
export packet
work="$RUNNER_TEMP/early-six-work"
mkdir -p "$work"
cd "$work"
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
git -C "$GITHUB_WORKSPACE/evidence" rev-parse HEAD
lean --version
check() {
  local name="$1"
  sha256sum "$name.lean"
  echo "+ lean -j1 -o $name.olean $name.lean"
  lean -j1 -o "$name.olean" "$name.lean" > "$name.log" 2>&1 || { cat "$name.log"; return 1; }
  cat "$name.log"
  python "$packet/checks/audit_lean_log.py" "$name.lean" "$name.log" || return 1
}
export -f check

take() {
  local module="$1" name="${1##*/}"
  cp "$packet/$module.lean" "$name.lean"
  check "$name"
}
pack() {
  local name="$1" dest="$RUNNER_TEMP/bundle-$1"
  mkdir "$dest"
  while read -r module; do
    test -s "$module.olean"
    for file in "$module.lean" "$module.log" "$module".olean* "$module".ir*; do
      if test -f "$file"; then cp "$file" "$dest"; fi
    done
  done < "$2"
  cd "$dest"
  git -C "$GITHUB_WORKSPACE/evidence" rev-parse HEAD >source-commit.txt
  lean --version >lean-version.txt
  sha256sum * >"$RUNNER_TEMP/digests-$name"
  cp "$RUNNER_TEMP/digests-$name" SHA256SUMS
  tar -cf - . | zstd -q -T2 -5 -o "$GITHUB_WORKSPACE/$name.tar.zst"
  cd "$work"
}
unpack() {
  local archive="$1" dest
  dest=$(mktemp -d)
  tar --zstd -xf "$archive" -C "$dest"
  (cd "$dest" && sha256sum --strict --quiet -c SHA256SUMS)
  rm "$dest/SHA256SUMS" "$dest/source-commit.txt" "$dest/lean-version.txt"
  mv "$dest/"* "$work/"
  rmdir "$dest"
}
case "$mode" in
  foundation)
    for mod in finite/PlanarGram finite/MixedGram finite/PatternSoundness finite/PatternRestriction certificates/CoverageCore certificates/CoverageRows certificates/CoverageCatalogue certificates/CoverageRooted certificates/CoverageBase certificates/EarlyCoverage certificates/ReducedExcluded certificates/EarlyPolicy certificates/CoverageBaseEncode certificates/CoverageEmbedding certificates/CoverageExtension certificates/CoverageCubes certificates/CubeEmbedding certificates/CoverageInduction certificates/CoverageBaseGeometry certificates/RootedEmbedding certificates/RootedRangeInduction certificates/EarlyGeometry certificates/AlgebraicCatalogue; do
      take "$mod"
    done
    export PYTHONPATH="$packet/checks:$packet/certificates"
    python "$packet/certificates/emit_actual_exclusions.py" "$packet/certificates" "$RUNNER_TEMP/exclusions"
    cp "$RUNNER_TEMP/exclusions/"*.lean .
    xargs -P 2 -n 1 bash -ec 'check "$1"' _ <"$RUNNER_TEMP/exclusions/exclusion-modules.txt"
    check AllActualExclusions
    python "$packet/certificates/emit_early.py" 5 "$RUNNER_TEMP/early5"
    cp "$RUNNER_TEMP/early5/"*.lean .
    xargs -P 3 -n 1 bash -ec 'check "$1"' _ <"$RUNNER_TEMP/early5/roots.txt"
    check AllEarly5
    for obj in *.olean; do echo "${obj%.olean}"; done >modules.txt
    pack early-six-foundation modules.txt
    ;;
  parents)
    for mod in CoverageCore CoverageRows CoverageCatalogue CoverageRooted; do take "certificates/$mod"; done
    python "$packet/certificates/emit_early.py" 6 "$RUNNER_TEMP/early6"
    mapfile -t roots <"$RUNNER_TEMP/early6/roots.txt"
    test "${#roots[@]}" -eq 269
    n=${#roots[@]}
    lo=$((SHARD*n/8))
    hi=$(((SHARD+1)*n/8))
    printf '%s\n' "${roots[@]:lo:hi-lo}" >selected.txt
    while read -r mod; do cp "$RUNNER_TEMP/early6/$mod.lean" .; done <selected.txt
    xargs -P 3 -n 1 bash -ec 'check "$1"' _ <selected.txt
    pack "early-six-parents-$SHARD" selected.txt
    ;;
  assemble)
    unpack "$GITHUB_WORKSPACE/inputs/early-six-foundation.tar.zst"
    for shard in {0..7}; do unpack "$GITHUB_WORKSPACE/inputs/early-six-parents-$shard.tar.zst"; done
    python "$packet/certificates/emit_early.py" 6 "$RUNNER_TEMP/early6"
    test "$(wc -l < "$RUNNER_TEMP/early6/roots.txt")" -eq 269
    while read -r mod; do
      cmp "$RUNNER_TEMP/early6/$mod.lean" "$mod.lean"
      test -s "$mod.olean"
    done <"$RUNNER_TEMP/early6/roots.txt"
    cp "$RUNNER_TEMP/early6/AllEarly6.lean" .
    check AllEarly6
    take certificates/integration/EarlyGeometryApplied
    grep -F "'Erdos132.Coverage.EarlyGeometry.six_site_root' depends on axioms:" EarlyGeometryApplied.log
    for obj in *.olean; do echo "${obj%.olean}"; done >modules.txt
    pack early-six modules.txt
    ;;
  *) exit 2 ;;
esac
