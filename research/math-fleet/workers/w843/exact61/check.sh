#!/usr/bin/env bash
set -euo pipefail

src="$1"
cert="$2"
build="$3"
results="$4"
objects="$build/objects"
generated="$build/generated"
mkdir -p "$objects" "$generated" "$results"
printf '%s  %s\n' c74b66fbcfeb74c850ed272615d6903162481fa48c87d8168cf91a1d235df458 "$cert" | sha256sum --check
python3 -I "$src/verify.py" > "$results/verified-integers.json"
cmp "$src/verified-integers.json" "$results/verified-integers.json"
python3 -I "$src/export_lean.py" "$cert" "$generated"
(cd "$generated" && sha256sum --check "$src/generated-sources.sha256")
cp -a "$generated/." "$results/generated-sources/"
export LEAN_PATH="$objects:${LEAN_PATH:-}"
inputs=("$src/IntegerWitness61.lean" "$src/GapWitness61.lean" "$src/WeightedLeaf61Core.lean" "$src/Reflection61.lean"
        "$generated"/Leaves61_*.lean "$generated/Cases61.lean" "$src/Lower61.lean" "$src/Exact61.lean")
: > "$results/source-sha256.txt"
: > "$results/commands.txt"
for input in "${inputs[@]}"; do
  file="${input##*/}"
  module="${file%.lean}"
  if grep -nE '\b(sorry|admit|axiom|native_decide|sorryAx)\b' "$input"; then exit 1; fi
  sha256sum "$input" >> "$results/source-sha256.txt"
  printf 'lean -j1 -DwarningAsError=true --root=%q -o %q %q\n' "${input%/*}" "$objects/$module.olean" "$input" >> "$results/commands.txt"
  lean -j1 -DwarningAsError=true --root="${input%/*}" -o "$objects/$module.olean" "$input" 2>&1 | tee "$results/$module.log"
  sha256sum "$objects/$module.olean" >> "$results/olean-sha256.txt"
done
python3 - "$results" <<'PY'
from pathlib import Path
import json,re,sys
results=Path(sys.argv[1])
need={"IntegerWitness61":["integer_cover_131"],
      "GapWitness61":["translated_residues","period_eq_prime_product","consecutive_units"],
      "WeightedLeaf61Core":["leafOK_of_bucketOK","blockedFromPrimes_of_leaf","blockedFromPrimes_of_all_residues"],
      "Reflection61":["coversFromPrimes_flip","no_cover_of_even_profile"],
      "Cases61":["no_cover_from_primes"],"Lower61":["cover_131","Y_sixty_one_lower"],
      "Exact61":["no_cover_132","cover_iff_length_le_131","Y_sixty_one","Y_from_61_to_66"]}
allowed={"propext","Quot.sound","Classical.choice"}
verified={}
for mod,names in need.items():
    log=(results/(mod+".log")).read_text()
    if "sorryAx" in log or "uses 'sorry'" in log or "error:" in log:raise ValueError(mod)
    for name in names:
        q="Fleet687.Exact61."+name
        matches=re.findall("'"+re.escape(q)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",log)
        if len(matches)!=1:raise ValueError(q)
        axs=[x.strip() for x in matches[0].split(",") if x.strip()]
        if not set(axs)<=allowed:raise ValueError((q,axs))
        verified[q]=axs
if len(list(results.glob("Leaves61_*.log")))!=59:raise ValueError("incomplete leaf-module checks")
(results/"theorem-audit.json").write_text(json.dumps(verified,indent=2)+"\n")
print("Kernel accepted",len(verified),"named declarations and all 59 leaf modules.")
PY
printf '0\n' > "$results/exit"
