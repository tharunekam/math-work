"""Test every single-literal deletion with the exact base, all prior candidates and all new rows present."""
import hashlib
import json
from pathlib import Path
import sys

from unit_closure import closure_for

original, catalogue, audited, output = map(Path,sys.argv[1:])
raw = original.read_bytes()
prior = catalogue.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
assert hashlib.sha256(prior).hexdigest() == "2a81dcd2c0423692952282f25694c2886665e40701fb7d5f9f52087bf6c03ea9"
report = json.loads(audited.read_bytes())
rows = report["rows"]
base = [tuple(map(int,s.split()[:-1])) for s in raw.splitlines()[1:]]
base.extend(tuple(r["clause"]) for r in json.loads(prior))
base.extend(tuple(r["dimacs"]) for r in rows)
assert len(base)==23410 and len(rows)==48
close = closure_for(base)
hits = []
tested = 0
for r in rows:
    if r["already_verified_eight"] or r["original_RUP_conflict_id"] is not None: continue
    seeds = [-v for v in r["dimacs"]]
    for omitted in seeds:
        facts,conflict=close([v for v in seeds if v!=omitted])
        tested += 1
        if conflict is not None: hits.append([r["row"],omitted,conflict,len(facts)])
assert tested==352
out={"assumed_clause_count":len(base),"tested":tested,"conflicts":hits}
output.write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out))
