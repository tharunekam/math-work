"""Count original AP visits and dependency-complete subtrees covered by authenticated bounded-shard receipts."""
from collections import Counter
import argparse
import json
from pathlib import Path
import re
from split_numeric import declarations, read_basis

parser=argparse.ArgumentParser()
parser.add_argument("basis",type=Path)
parser.add_argument("out",type=Path)
parser.add_argument("receipts",nargs="+",type=Path)
args=parser.parse_args()
basis=read_basis(args.basis)
steps={}
by_shard={}
for n in range(16):
    src=basis.read(f"APShard{n:02}.lean").decode()
    ids=[]
    for cut,term in declarations(src):
        m=re.search(r"refuteChunk s\d+ \[([^\]]*)\] \[([^\]]*)\]",term)
        deps=[int(x[1:]) for x in m[1].split(",") if x]
        words=[]
        for number in m[2].split(","):
            v=int(number,0)
            while v>1:
                v,w=divmod(v,8192)
                words.append(w)
            assert v==1
        assert all(d<cut for d in deps)
        assert Counter(w-5000 for w in words if w>=5000)==Counter(range(len(deps)))
        steps[cut]=(deps,sum(w<5000 for w in words))
        ids.append(cut)
    by_shard[n]=ids
assert len(steps)==1463 and sum(w for d,w in steps.values())==201363
checked=set();stages=[]
for file in args.receipts:
    info=json.loads(file.read_bytes())
    n=int(info["shard"])
    assert info["all_cut_indices"]==by_shard[n] and all(r["exit"]==0 for r in info["verified_receipts"].values())
    assert not checked.intersection(by_shard[n]) and info["cuts"]==len(by_shard[n])
    checked.update(by_shard[n])
    stages.append({"shard":n,"job":info["job"],"artifact":info["artifact"],"digest":info["archive_sha256"]})
closed=set();subtree={}
for cut in sorted(steps):
    ds,words=steps[cut]
    if cut in checked and all(d in closed for d in ds):
        closed.add(cut)
        subtree[cut]=words+sum(subtree[d] for d in ds)
children={d for cut in closed for d in steps[cut][0]}
roots=sorted(closed-children,key=lambda c:(-subtree[c],c))
doc={"source_certificate_sha256":"64a3ff0141a4d6f70b41de8fb1c509c39d24e00bcd7079e9730ad57a4800ad8b",
     "shards":sorted(stages,key=lambda r:r["shard"]),"checked_cut_count":len(checked),
     "checked_original_AP_visits":sum(steps[c][1] for c in checked),
     "checked_dependency_free_leaves":sum(not steps[c][0] for c in checked),
     "dependency_complete_cut_count":len(closed),"dependency_complete_original_visits":sum(steps[c][1] for c in closed),
     "maximal_complete_subtrees":len(roots),"largest_complete_subtrees":[[c,subtree[c]] for c in roots[:12]],
     "root_dependencies_complete":1462 in closed,
     "scope":"Dependency completeness is computed from the checked numerical cut statements. Full root kernel linkage has its own APJoined receipt."}
args.out.write_text(json.dumps(doc,indent=2)+"\n")
print(json.dumps({k:v for k,v in doc.items() if k not in ('shards','scope','largest_complete_subtrees')}))
