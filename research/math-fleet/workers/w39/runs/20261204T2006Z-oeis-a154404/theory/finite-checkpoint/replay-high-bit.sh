#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
generated=${1:-replay-output}
mkdir -p "$generated"
python - "$generated" <<'PY'
import json
import sys
from pathlib import Path
out = Path(sys.argv[1])
for name in ["pair-128-p79", "pair-65-p31", "pair-65-p37", "pair-65-variable45"]:
    data = json.loads(Path(name + ".json").read_text())
    fields = [data["first_N"], data["M"], data["upper"], str(len(data["surviving_shifts"])), *data["surviving_shifts"]]
    (out / (name + ".in")).write_text("\n".join(fields) + "\n")
PY
g++ -O3 -std=c++17 rank_pair_wheel.cpp -lgmpxx -lgmp -o "$generated/rank"
g++ -O3 -std=c++17 exhaust_pair_progression.cpp -lgmpxx -lgmp -o "$generated/exhaust"
"$generated/rank" "$generated/pair-128-p79.in" 0 2097152 4000 2048 "$generated/pair-128-run0.tsv"
"$generated/rank" "$generated/pair-65-p31.in" 0 4194304 4000 8192 "$generated/pair-65-31-run0.tsv"
"$generated/rank" "$generated/pair-65-p31.in" 4194304 179757620 1600 65536 "$generated/pair-65-31-rest.tsv"
"$generated/rank" "$generated/pair-65-p37.in" 0 4971673 4000 8192 "$generated/pair-65-37-run0.tsv"
"$generated/rank" "$generated/pair-65-variable45.in" 0 4486633 5000 8192 "$generated/pair-65-variable45-run.tsv"
"$generated/exhaust" "$generated/pair-65-p37.in" 0 4971673 "$generated/witness-indices.bin" "$generated/unresolved.txt"
python exact_small_candidate.py 45630229389144916165 --output "$generated/best-66bit-candidate.json"
python - "$generated" <<'PY'
import json
import sys
from pathlib import Path
from hashlib import sha256
out = Path(sys.argv[1])
receipt = json.loads(Path("high-bit-search-receipt.json").read_text())
observed = {sha256(p.read_bytes()).hexdigest() for p in out.glob("*.tsv")}
expected = {r["raw_rank_file_sha256"] for row in receipt for r in row["runs"]}
assert expected == observed
assert sha256((out/"witness-indices.bin").read_bytes()).hexdigest() == json.loads(Path("exhaustive-66bit-receipt.json").read_text())["sha256_witness_indices"]
assert (out/"unresolved.txt").read_text() == ""
assert (out/"best-66bit-candidate.json").read_bytes() == Path("best-66bit-candidate.json").read_bytes()
print("All ranking, exhaustive-witness and exact-candidate hashes match.")
PY
