"""Restrict each new signed clause to the saved partial assignments using literal membership only."""
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import sys

affine,frontier,ledger,out=map(Path,sys.argv[1:])
def sha(d):return hashlib.sha256(d).hexdigest()
front=gzip.decompress(frontier.read_bytes()); base=ledger.read_bytes(); a=affine.read_bytes()
assert sha(front)=="3f15604b434f2ebb3e668e20292d4850ea36c57a13d99a1498794e77bd17741a"
assert sha(base)=="10ebcdee9fed98a05c4b9d8b3466a55931128a04b5b65756b536ff330d864c19"
assert sha(a)=="8a57902777cee4b4efbc91e69b46546f6d7a8fed1fbab59998e6d81c4db39a0b"
old=json.loads(front)["pending"]; frozen=[r["cube"] for r in json.loads(base)]
rows=json.loads(a)["translated_reflected_negative_clauses_dimacs"]
fresh=[i for i in range(46) if i!=43]; assert set(rows[43])=={-262,-249,-230,-166,-191,-204,-205,-170}
assert len(old)==53 and len(frozen)==488
def score(cl,cube):
    if set(cl)&cube:return "true"
    return len([l for l in cl if -l not in cube])
def check(cubes,choices):
    cells=[set(c) for c in cubes]
    assert all(not (c & {-x for x in c}) for c in cells)
    hist=Counter(); byrow=[]; byguard=[]
    for i in choices:
        h=Counter(score(rows[i],c) for c in cells)
        byrow.append({"row":i,"histogram":{str(k):v for k,v in h.items()}});hist.update(h)
    for i,c in enumerate(cells):
        live={r:score(rows[r],c) for r in choices if score(rows[r],c)!="true"}
        shortest=min(live.values()) if live else None
        byguard.append({"guard":i,"active":len(live),"minimum_unassigned":shortest,
            "tightest_rows":[r for r,w in live.items() if w==shortest] if shortest is not None and shortest<=6 else []})
    return {"guard_count":len(cells),"pairs":len(cells)*len(choices),"histogram":{str(k):v for k,v in hist.items()},
        "guards_with_active_rows":sum(r["active"]>0 for r in byguard),"already_satisfied_in_every_guard":[r["row"] for r in byrow if r["histogram"].get("true")==len(cubes)],
        "min_length_by_guard":dict(Counter("all_true" if r["minimum_unassigned"] is None else str(r["minimum_unassigned"]) for r in byguard)),
        "rows":byrow,"guards":byguard}
firstred=[[-(x+1) for x in range(261,k)]+[k+1] for k in range(261,276)]
r=[249,230,166,191,204,205,170]; firstblue=[[262]+r[:i]+[-r[i]] for i in range(7)]
data={"method":"Literal membership in each partial assignment; a number counts the negative literals still unassigned after applying that guard. No propagation or SAT search is used.",
    "case_inputs":{"W02_pending_uncompressed_sha256":sha(front),"frozen_ledger_sha256":sha(base),"source_affine_sha256":sha(a)},
    "omitted_previously_proved_row":43,"new_rows":fresh,
    "historical_frontier":check(old,fresh),"frozen_guards":check(frozen,fresh),
    "first_red_261_through_275":check(firstred,fresh),"first_blue_after_red_261":check(firstblue,fresh),
    "original_row_control":{"historical_frontier":check(old,[43])["histogram"],"frozen_guards":check(frozen,[43])["histogram"]}}
out.write_text(json.dumps(data,separators=(",",":"))+"\n")
for n in ("historical_frontier","frozen_guards","first_red_261_through_275","first_blue_after_red_261"):
    z=data[n];print(n,z["histogram"],z["min_length_by_guard"],"active_guards",z["guards_with_active_rows"],"uniformly redundant",z["already_satisfied_in_every_guard"])
