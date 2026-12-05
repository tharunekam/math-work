"""Compute a finite shard of distinct source-only positive hypotheses, checkpointing all real proof tranches."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

packet, formula, roster, proposal, work=map(lambda p:Path(p).resolve(),sys.argv[1:6])
shard=int(sys.argv[6]); nshards=int(sys.argv[7]); limit=int(sys.argv[8])
sys.path.insert(0,str(packet.parent/"lean"/"exact87"))
from github_checkpoint import publish
sha=lambda b:hashlib.sha256(b).hexdigest()
work.mkdir(exist_ok=True,parents=True)
checked=work/"checked";checked.mkdir(exist_ok=True)
(work/"roots.json").write_bytes(roster.read_bytes())
assert sha(formula.read_bytes())=="0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729"
assert sha(roster.read_bytes())=="31ddc2388f82da684bd318eb6a72f0dea6234ed5b0713b3db427735db9c6a612"
assert 0 <= shard < nshards and limit > 0
proposal_bytes = proposal.read_bytes()
assert sha(proposal_bytes) == os.environ["W117_POSITIVE_INPUT_SHA"]
source=json.loads(proposal_bytes)
assert source["source_formula_sha256"] == sha(formula.read_bytes()) and source["roster_sha256"] == sha(roster.read_bytes())
baseline_path=proposal.parent.parent/("global-exact-"+str(source["baseline_count"])+".json")
assert sha(baseline_path.read_bytes()) == source["baseline_sha256"]
baseline=json.loads(baseline_path.read_bytes())
known=set(baseline["ids"])
assert len(known) == baseline["count"] == source["baseline_count"]
rows=source["selected"]
reserved=int(os.environ["W117_LOCAL_RESERVED_PREFIX"])
assert 0 <= reserved < len(rows)
ids=list(range(reserved+shard,len(rows),nshards))
assert len(rows) == source["distinct_original_positive_sets"]
frozen=set()
for row in rows:
    assert row['g']==sorted(set(row['g'])) and all(1<=c<=278 for c in row['g'])
    assert not set(row['target'])&frozen and not any(1200<=i<=1800 for i in row['target'])
    frozen.update(row['target'])
assert len(frozen)==source["assigned_prior_canonical_ids"]
assert frozen == {i for i in range(2191) if i not in known and not 1200<=i<=1800}
prog=work/"hit-original"
subprocess.run(["cc","-std=c11","-O2","-mpopcnt","-Wall","-Wextra",str(packet/"hit_original.c"),"-o",str(prog)],check=True)
outcomes=[];commits=[]
prefix="research/math-fleet/workers/w117/ap-only-eight/spectrum/reductions/positive-cohorts/remaining-positives"
env=dict(os.environ,W117_ORIGINAL_FORMULA=str(formula),W117_BARE_ORIGINAL="1",W117_PROPOSAL_COMMIT=os.environ["GITHUB_SHA"],W117_PROPOSAL_PATH="positive-cohorts/remaining-positives.json")
env.update(W117_BASELINE_COUNT=str(source["baseline_count"]),W117_BASELINE_COMMIT=source["baseline_pin"])
for start in range(0,len(ids),6):
    selected=ids[start:start+6];tag="b"+str(start//6)
    subprocess.run([sys.executable,str(packet/"native_cohort.py"),str(prog),str(formula),str(proposal),str(checked),str(limit),*map(str,selected)],check=True)
    subprocess.run([sys.executable,str(packet/"package_cohorts.py"),str(work),tag,*map(str,selected)],check=True,env=env)
    body=(work/(tag+".json")).read_bytes();doc=json.loads(body)
    archive=(work/(tag+".zip")).read_bytes()
    assert sha(archive)==doc["archive_sha256"]
    # A genuine satisfying assignment would refute the global upstream goal, irrespective of the current red list.
    sat=[]
    for i in selected:
        detail=json.loads((checked/(str(i)+".json")).read_bytes())
        if detail["result"]["status"]=="original-satisfying-model":sat.append(detail)
    doc.update(run=os.environ["GITHUB_RUN_ID"],code=os.environ["GITHUB_SHA"],shard=shard,proposals_sha256=sha(proposal.read_bytes()),initial_coverage=source["baseline_count"],assigned_batch=selected,cap=limit)
    if sat:doc["verified_satisfying_models"]=sat
    milestone=None
    if doc["covered"] or sat:
        milestone=publish(prefix,"s"+str(shard)+"/"+tag,{"index.json":(json.dumps(doc,indent=2)+"\n").encode(),"certificates.zip":archive},
       "W117: source geometric batch "+str(shard)+"/"+tag+" certifies "+str(len(doc["covered"]))+" previously open W02 guard(s) under weaker red assumptions")
    commits.append([tag,milestone]);outcomes.extend(doc["entries"])
    print(tag,milestone,len(doc["covered"]),flush=True)
    if sat:break
summary={"run":os.environ["GITHUB_RUN_ID"],"source":os.environ["GITHUB_SHA"],"shard":shard,"reserved_local_prefix":reserved,"assigned":ids,"completed_batches":commits,
         "certified_cases":[r["index"] for r in outcomes if r["status"]=="original-only-exclusion"],
         "certified_original_guards":sorted({j for r in outcomes for j in r.get("covered",[])}),
         "bounded_cases":[r["index"] for r in outcomes if r["status"]=="bounded"]}
(work/"summary.json").write_text(json.dumps(summary,indent=2)+"\n")
print(publish(prefix,"s"+str(shard)+"/complete",{"index.json":(work/"summary.json").read_bytes()},"W117: reconcile original-only positive shard "+str(shard)),flush=True)

