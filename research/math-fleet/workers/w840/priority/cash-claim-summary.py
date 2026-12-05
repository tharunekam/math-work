"""Summarize original ownership evidence without treating historical mentions as active claims."""
import json
from hashlib import sha1
from pathlib import Path
import re
import sys
root=Path("research/math-fleet/workers/w840/priority")
raw=(root/"cash-roots.json").read_bytes()
assert sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest()=="6c3fda6ef6e49109bf9a08cce4f953bbdaed7062"
record=json.loads(raw)
prior=json.loads((root/"prize-pr-index-6464.json").read_bytes())
assert prior["heads"]==6464 and len(record["cash_roots"])==64
view={}
for key,row in record["cash_roots"].items():
    owners={}
    for hit in row["worker_records"]:
        for branch,path in hit["locations"]:
            name=branch.rsplit("/",1)[-1]
            owners.setdefault(name,set()).add((path,hit["field"],str(hit["value"])))
    cases=prior["families"][key]
    view[key]={"canonical_family_count":len(row["canonical"]),"canonical_direct":row["canonical"].get("proofs/"+key+".lean"),"fork_changed_paths":len(row["fork_changes"]),
               "worker_evidence":{w:[list(t) for t in sorted(lines)] for w,lines in sorted(owners.items())},
               "prior_open_filing_numbers":sorted({x["pr"] for x in cases}),
               "prior_filing_numbers_outside_two_mass_revisions":sorted({x["pr"] for x in cases if x["pr"] not in (194321,194681)})}
summary={"canonical":record["canonical_head"],"workers":len(record["worker_heads"]),"fork_heads":len(record["fork_heads"]),"claim_files":record["claim_files"],"physical_source_blob":"6c3fda6ef6e49109bf9a08cce4f953bbdaed7062","pr_inventory":47562699041,"roots":view}
p=Path("evidence/cash-claim-summary.json");p.parent.mkdir(exist_ok=True)
p.write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
for k,v in view.items():
    if not v["canonical_direct"] and not v["prior_filing_numbers_outside_two_mass_revisions"] and v["fork_changed_paths"]==0:
        print("PRIZE_CANDIDATE "+json.dumps({k:v}),flush=True)
