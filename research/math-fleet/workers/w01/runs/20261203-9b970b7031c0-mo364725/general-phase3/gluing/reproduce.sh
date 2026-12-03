#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
if [[ ${1:-} != --inside ]]; then
  root=$PWD
  while [[ ! -x "$root/lean-runtime/run-v2" ]]; do
    [[ "$root" != / ]] || exit 2
    root=$(dirname "$root")
  done
  exec "$root/lean-runtime/run-v2" bash "$here/reproduce.sh" --inside
fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cp -R "$here/prerequisites/." .
cp "$here/Gluing.lean" .
export LEAN_PATH="$tmp:$LEAN_PATH"
for src in OMAStatements/S_mo_364725 OMAReductions/R_mo_364725_R1 Gluing; do
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$src.olean" "$src.lean"
done
{
  echo "import Gluing"
  for t in acyclic_inter_of_union acyclic_union_of_inter acyclic_union_iff_inter isComplex_union hasDim_union_of_card_le; do
    echo "#print axioms W01MO364725.Gluing.$t"
  done
} > Audit.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false Audit.lean
