"""Extend a completed upstream PR inventory to all four exact five-eighths filing paths."""
from datetime import datetime, timedelta, timezone
from hashlib import sha256
from pathlib import Path
import gzip
import json
import re
import sys

# The original census module pins the repository, GraphQL fields and Git-object reader.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "five-eighths-census"))
import pulls

STEP = "Erdos687.erdos_687.parts.iii.R3.H1.R1.H1"
MASS = STEP + ".R1.H1"
TARGETS = ["proofs/"+STEP+".lean", "reductions/"+STEP+".R2.lean",
           "proofs/"+MASS+".lean", "reductions/"+MASS+".R1.lean"]
EXISTING = {"reductions/"+STEP+".R1.lean":"e03c5951a50b1d51cefebcd3b7601c3d36341341",
            "proofs/"+STEP+".R1.H2.lean":"c9989bea81532c2aed47ab6377e3c1df3bab0600"}


def current_rows(owner, original):
    if original.get("complete") is not True or original["provider_open"] != original["observed_open"]:
        raise ValueError("the original exhaustive upstream population is incomplete")
    records = original["records"].copy()
    cursor = None
    query = ('query($o:String!,$c:String){repository(owner:$o,name:"open-math-agents"){'
             'pullRequests(first:100,after:$c,orderBy:{field:UPDATED_AT,direction:DESC})'
             '{nodes{'+pulls.FIELDS+'} pageInfo{hasNextPage endCursor}}}}')
    while True:
        page = pulls.gql(query, o=owner, c=cursor)["pullRequests"]
        finished = False
        for row in page["nodes"]:
            if row["updatedAt"] < original["started"]:
                finished = True
            else:
                records[str(row["number"])] = row
        info = page["pageInfo"]
        if finished or not info["hasNextPage"]:
            break
        if cursor == info["endCursor"] or not info["endCursor"]:
            raise ValueError("repeated delta cursor")
        cursor = info["endCursor"]
    total = pulls.gql('query($o:String!){repository(owner:$o,name:"open-math-agents")'
                      '{pullRequests(states:OPEN){totalCount}}}',o=owner)["pullRequests"]["totalCount"]
    if sum(r["state"]=="OPEN" for r in records.values()) != total:
        raise ValueError("current open-PR total changed during the delta")
    cutoff=(datetime.now(timezone.utc)-timedelta(days=3)).isoformat(timespec="seconds").replace("+00:00","Z")
    return {n:r for n,r in records.items() if r["state"]=="OPEN" or
            (r.get("mergedAt") and r["mergedAt"]>=cutoff)}, total, cutoff


def run(owner, path):
    began = pulls.now()
    raw = path.read_bytes()
    original = json.loads(gzip.decompress(raw))
    rows, total, cutoff = current_rows(owner, original)
    heads = {}
    for number, row in rows.items():
        oid = row["headRefOid"]
        if not re.fullmatch("[0-9a-f]{40}",oid):
            raise ValueError("invalid PR head in original or current population")
        heads.setdefault(oid,[]).append(number)
    query = 'query($o:String!){repository(owner:$o,name:"open-math-agents"){%s}}'
    controls = list(EXISTING.items())
    # Use the known canonical base also in the fork, whose default branch need not be current.
    base = "f45564a448823c7570ccf4e7df8cd33c22e3790c"
    answer = pulls.gql(query % " ".join('p%d:object(expression:"%s:%s"){oid}'%(i,base,p)
                                       for i,(p,_) in enumerate(controls)),o=owner)
    for i,(_,expected) in enumerate(controls):
        if (answer.get("p"+str(i)) or {}).get("oid") != expected:
            raise ValueError("known canonical file was not returned by the object reader")
    found, missing = {}, []
    distinct = sorted(heads)
    for offset in range(0,len(distinct),96):
        group = distinct[offset:offset+96]
        fields=[]
        for i,oid in enumerate(group):
            fields.append('c%d:object(oid:"%s"){oid}'%(i,oid))
            fields.extend('f%d_%d:object(expression:"%s:%s"){oid}'%(i,j,oid,p)
                          for j,p in enumerate(TARGETS))
        result=pulls.gql(query % " ".join(fields),o=owner)
        for i,oid in enumerate(group):
            if (result.get("c"+str(i)) or {}).get("oid") != oid:
                missing.append({"head":oid,"prs":heads[oid]})
                continue
            matches={p:result["f%d_%d"%(i,j)]["oid"] for j,p in enumerate(TARGETS)
                     if result.get("f%d_%d"%(i,j)) is not None}
            if matches:
                found[oid]={"paths":matches,"prs":heads[oid]}
        if offset % 3072 == 0:
            print("PATHS",owner,min(offset+len(group),len(distinct)),len(distinct),flush=True)
            pulls.save(owner+"-extended-prefix",{"checked":min(offset+len(group),len(distinct)),
                       "targets":TARGETS,"found":found,"unresolved":missing})
    result={"owner":owner,"source_inventory_sha256":sha256(raw).hexdigest(),
            "source_inventory_observed":original["observed"],"started":began,"observed":pulls.now(),
            "current_open":total,"recent_merge_cutoff":cutoff,"covered_prs":len(rows),
            "distinct_heads":len(distinct),"exact_paths":TARGETS,"hits":found,"unresolved":missing,
            "complete":not missing}
    pulls.save(owner+"-extended-heads",heads)
    pulls.save(owner+"-extended-results",result)
    print("EXTENDED_RESULT",json.dumps(result,separators=(",",":")),flush=True)
    if missing:
        raise ValueError("one or more head objects require direct reconciliation")


if __name__ == "__main__":
    run(sys.argv[1],Path(sys.argv[2]))
