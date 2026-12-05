"""Compare labeled DIMACS clauses as signed sets and independently enumerate both affine orientations."""
import hashlib
import json
import sys
from pathlib import Path

affine, catalogue, out = map(Path, sys.argv[1:])
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
if sha(affine) != "8a57902777cee4b4efbc91e69b46546f6d7a8fed1fbab59998e6d81c4db39a0b":
    raise ValueError("Unexpected W02 affine input")
if sha(catalogue) != "2a81dcd2c0423692952282f25694c2886665e40701fb7d5f9f52087bf6c03ea9":
    raise ValueError("Unexpected prior 1760-clause catalogue")
j=json.loads(affine.read_text())
seeds=[x-20 for x in j["source_positions_0based"]]
rows=j["translated_reflected_negative_clauses_dimacs"]
def key(xs):
    return tuple(sorted(xs))
known={key(item["clause"]):item for item in json.loads(catalogue.read_text())}
maps={}
for offset in range(23):
    for reversed_ in (False,True):
        positions=[offset+(255-x if reversed_ else x) for x in seeds]
        maps[key([-1-x for x in positions])]=(offset,reversed_)
assert set(maps)=={key(c) for c in rows} and len(known)==1760 and len(maps)==len(rows)==46
base=key(-1-x for x in j["source_positions_0based"])
detail=[]
for r in rows:
    t=key(r);u=set(t); offset,rev=maps[t]
    detail.append({"clause":r,"offset":offset,"reverse":rev,"same_as_prior_1760":t in known,
        "subsumed_by_prior":sum(set(y)<=u for y in known),"subsumes_prior":sum(u<=set(y) for y in known),
        "already_kernel_verified_original_eight":t==base})
doc={"w02_affine_input_sha256":sha(affine),"w117_catalogue_sha256":sha(catalogue),
     "prior_count":len(known),"distinct_affine_placements":len(maps),
     "exact_overlap":sum(x["same_as_prior_1760"] for x in detail),
     "subsumed_by_any_prior":sum(bool(x["subsumed_by_prior"]) for x in detail),
     "subsumes_at_least_one_prior":sum(bool(x["subsumes_prior"]) for x in detail),
     "previously_kernel_checked_eight_count":sum(x["already_kernel_verified_original_eight"] for x in detail),
     "new_beyond_1760_and_checked_original":sum(not x["same_as_prior_1760"] and not x["already_kernel_verified_original_eight"] for x in detail),
     "placements":detail}
out.write_text(json.dumps(doc,indent=2)+"\n")
print(json.dumps({k:v for k,v in doc.items() if k!="placements"}))
