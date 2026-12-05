#!/usr/bin/env bash
set -euo pipefail

src="$1"
cert="$2"
build="$3"
results="$4"
objects="$build/objects"
generated="$build/generated"
mkdir -p "$objects" "$generated" "$results"

printf '%s  %s\n' 08cde21edcee1e6035df58b06277ee5005b60bab8f66df306e39550d328dfdc9 "$cert" | sha256sum --check
python3 -I "$src/export_lean.py" "$cert" "$generated"
(cd "$generated" && sha256sum --check "$src/cases.sha256")
cp -a "$generated/." "$results/case-sources/"
export LEAN_PATH="$objects:${LEAN_PATH:-}"
inputs=("$src/WeightedLeaf59Core.lean" "$src/Reflection59.lean" "$src/IntegerWitness59.lean"
        "$generated"/Leaves59_*.lean "$generated/Cases59.lean" "$src/Finite59.lean"
        "$src/WeightedLeaf59.lean" "$src/Witness59.lean" "$src/Exact59.lean")
: > "$results/source-sha256.txt"
for input in "${inputs[@]}"; do
  file="${input##*/}"
  module="${file%.lean}"
  sha256sum "$input" >> "$results/source-sha256.txt"
  lean -j1 --root="${input%/*}" -o "$objects/$module.olean" "$input" 2>&1 | tee "$results/$module.log"
done

python3 - "$results" <<'PY'
from pathlib import Path
import re
import sys

results = Path(sys.argv[1])
expected = {
    'WeightedLeaf59Core': {'blockedFromPrimes_of_leaf', 'blockedFromPrimes_of_all_residues', 'leafOK_of_bucketOK'},
    'WeightedLeaf59': {'blocked_of_leaf', 'blocked_of_all_residues'},
    'Reflection59': {'coversFromPrimes_flip', 'no_cover_of_even_profile'},
    'IntegerWitness59': {'witness_covers_all_117', 'listed_iff_small_prime', 'lower_117_by_prime_divisors'},
    'Cases59': {'no_cover_from_primes'},
    'Finite59': {'cover_iff_length_le_117'},
    'Witness59': {'primeByDivisors_iff_natPrime', 'cover_117'},
    'Exact59': {'isCoveredByResidues_iff_length_le_117', 'no_cover_118', 'Y_fifty_nine'},
}
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for module, names in expected.items():
    output = (results / f'{module}.log').read_text()
    reports = re.findall(r"'Fleet687\.Exact59\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
    if {name for name, _ in reports} != names:
        sys.exit(f'Unexpected or missing axiom report in {module}: {output}')
    for name, line in reports:
        found = {a.strip() for a in line.split(',') if a.strip()}
        if found - allowed:
            sys.exit(f'{name} depends on additional axioms: {found - allowed}')
PY
