"""Enumerate compatible pairs and independently replay each emitted unit-propagation chain."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import subprocess
from hashlib import sha256
import time

p=ArgumentParser(description=__doc__)
for name in ("tree","cnf","binary","work","receipt"):p.add_argument(name,type=Path)
a=p.parse_args();a.work.mkdir(exist_ok=True,parents=True)
nodes=json.loads(a.tree.read_bytes())["nodes"]
triples=list(combinations(range(16),3))
rev={i:triples.index(tuple(15-x for x in reversed(t)))+1 for i,t in enumerate(triples,1)}
cases={n:set(r["units"]) for n,r in sorted(nodes.items()) if r["status"]=="solved"}
pairs={}
for n,x in cases.items():
    for m,y in cases.items():
        if m<n:continue
        u=x | {rev[abs(l)]*(1 if l>0 else -1) for l in y}
        if all(-l not in u for l in u):pairs[n,m]=u
inputs=a.work/"pair-assumptions.txt";out=a.work/"unit-results.txt"
inputs.write_text("".join(f"{n} {m} "+" ".join(map(str,sorted(u)))+"\n" for (n,m),u in pairs.items()))
start=time.monotonic()
subprocess.run([str(a.binary.resolve()),str(a.cnf),str(inputs),str(out)],check=True)
elapsed=time.monotonic()-start
clauses=[list(map(int,s.split()[:-1])) for s in a.cnf.read_text().splitlines() if s and s[0] not in "pc"]
lengths=[];total=0;self_closed=0
for line in out.read_text().splitlines():
    n,m,status,*indices=line.split();total+=1
    if status=="open":continue
    assert status=="closed"
    assigned=set(pairs[n,m])
    for k,index in enumerate(indices):
        clause=clauses[int(index)]
        assert not any(l in assigned for l in clause)
        unset=[l for l in clause if -l not in assigned]
        if k+1==len(indices):assert not unset
        else:
            assert len(unset)==1
            assigned.add(unset[0])
    lengths.append(len(indices));self_closed+=(n==m)
assert total==len(pairs)
digest=lambda p:sha256(p.read_bytes()).hexdigest()
summary={"all_compatible_pairs":total,"closed_by_checked_unit_chains":len(lengths),"self_pairs_closed":self_closed,"remaining_pairs":total-len(lengths),
    "total_reason_clauses":sum(lengths),"shortest":min(lengths) if lengths else None,"longest":max(lengths) if lengths else None,
    "histogram":dict(sorted(Counter(lengths).items())),"propagation_seconds":round(elapsed,3),"cnf_sha256":digest(a.cnf),"tree_sha256":digest(a.tree),"assumptions_sha256":digest(inputs),"chains_sha256":digest(out)}
a.receipt.write_text(json.dumps(summary,indent=2)+"\n")
print({k:v for k,v in summary.items() if k!="histogram"})
