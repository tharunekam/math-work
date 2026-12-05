"""Audit all interior and endpoint rows against the exact original formula, with unit propagation."""
from collections import defaultdict, deque
import hashlib
import json
from pathlib import Path
import sys

if len(sys.argv) not in (6,8) or (len(sys.argv)==8 and sys.argv[6]!="--catalogue"):
    raise SystemExit("Use original.cnf interior.json endpoint.json report.json selected.cnf [--catalogue motifs.json]")
cnf, interior, endpoint, report, selected_cnf = map(Path,sys.argv[1:6])
catalogue = Path(sys.argv[7]) if len(sys.argv)==8 else None
raw = cnf.read_bytes()
assert hashlib.sha256(raw).hexdigest() == "0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
base = [tuple(map(int,line.split()[:-1])) for line in raw.splitlines()[1:]]
assert len(base) == 21602
ordinary = json.loads(interior.read_bytes())["placements"]
extra = json.loads(endpoint.read_bytes())["placements"]
rows = [r["clause"] for r in ordinary] + [r["signed_dimacs"] for r in extra]
assert len(rows) == 48 and len({frozenset(c) for c in rows}) == 48
old = [i for i,r in enumerate(ordinary) if r["already_kernel_verified_original_eight"]]
assert old == [43]
if catalogue is not None:
    material = catalogue.read_bytes()
    assert hashlib.sha256(material).hexdigest() == "2a81dcd2c0423692952282f25694c2886665e40701fb7d5f9f52087bf6c03ea9"
    prior = [tuple(row["clause"]) for row in json.loads(material)]
    assert len(prior)==1760
    base += prior + [tuple(rows[43])]
incidence = defaultdict(list)
for cid,clause in enumerate(base,1):
    for literal in clause: incidence[literal].append(cid)

def unit_closure(assumptions):
    facts = set()
    queue = deque((v,0) for v in assumptions)
    queue.extend((c[0],i) for i,c in enumerate(base,1) if len(c) == 1)
    while queue:
        literal,reason = queue.popleft()
        if literal in facts: continue
        if -literal in facts: return facts,reason
        facts.add(literal)
        for i in incidence[-literal]:
            clause = base[i-1]
            if any(v in facts for v in clause): continue
            left = [v for v in clause if -v not in facts]
            if not left: return facts,i
            if len(left)==1: queue.append((left[0],i))
    for clause in base:
        if not any(v in facts for v in clause):
            assert sum(-v not in facts for v in clause) >= 2
    return facts,None

results = []
chosen = []
for i,c in enumerate(rows):
    sc = set(c)
    subs = [j for j,q in enumerate(base,1) if len(q)<=len(c) and all(v in sc for v in q)]
    facts,conflict = unit_closure([-x for x in c])
    results.append({"row":i,"dimacs":c,"subsuming_original_ids":subs,"original_RUP_conflict_id":conflict,
                    "closure_fact_count":len(facts),"already_verified_eight":i in old})
    if not subs and conflict is None and i not in old:
        chosen.append(c)
if catalogue is not None:
    conflicts = [r["row"] for r in results if r["original_RUP_conflict_id"] is not None]
    assert conflicts == [28,29,32,43] and len(chosen)==44
    selected_cnf.write_text("p cnf 278 44\n"+"".join(" ".join(map(str,c))+" 0\n" for c in chosen))
    report.write_text(json.dumps({"original_clause_count":21602,"candidate_motif_count":1760,
        "previous_kernel_eight_clause_added":True,"augmented_formula_count":len(base),
        "prior_catalogue_sha256":hashlib.sha256(catalogue.read_bytes()).hexdigest(),
        "original_formula_sha256":hashlib.sha256(raw).hexdigest(),"RUP_rows_on_augmented_formula":conflicts,
        "surviving_candidate_rows":[r["row"] for r in results if r["original_RUP_conflict_id"] is None],
        "closures":[{"row":r["row"],"count":r["closure_fact_count"],"conflict_clause_id":r["original_RUP_conflict_id"]} for r in results]
    },indent=2)+"\n")
    raise SystemExit(0)
assert [r["row"] for r in results if r["subsuming_original_ids"]] == [28,29,32]
assert [r["row"] for r in results if r["original_RUP_conflict_id"] is not None] == [28,29,32]
assert len(chosen)==44
selected_cnf.write_text("p cnf 278 44\n"+"".join(" ".join(map(str,c))+" 0\n" for c in chosen))
report.write_text(json.dumps({"original_formula_sha256":hashlib.sha256(raw).hexdigest(),"source_clause_count":len(base),
    "interior":46,"endpoint_extension":2,"already_verified_eight":[43],"original_subsumed":[28,29,32],
    "original_RUP_already_refuted":[28,29,32],"interior_surviving":42,"total_surviving":len(chosen),
    "selected_DIMACS_sha256":hashlib.sha256(selected_cnf.read_bytes()).hexdigest(),"rows":results},indent=2)+"\n")
