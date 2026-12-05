"""Retain the exact failed-literal and unit reasons on which a final contradiction depends."""
import argparse
from collections import Counter
import hashlib,json,lzma
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for x in ['cnf','trace','output']:p.add_argument(x,type=Path)
a=p.parse_args()
rows=[list(map(int,l.split()[:-1])) for l in a.cnf.read_text().splitlines() if l and l[0] not in 'cp']
def replay(known,indices,conflict):
    local=set(known);needs=set();new=set()
    for k,j in enumerate(indices):
        row=rows[j];assert all(lit not in local for lit in row)
        free=[x for x in row if -x not in local]
        assert len(free)==(0 if conflict and k==len(indices)-1 else 1)
        for x in row:
            if -x not in new and -x in local:needs.add(-x)
        if free:local.add(free[0]);new.add(free[0])
    return needs,local
def finish(initial,actions):
    if not actions or actions[-1][0]!='X':return None
    last=actions[-1][1];need={-x for x in rows[last]};kept=[['X',last]]
    for tag,x,*ids in reversed(actions[:-1]):
        if x not in need:continue
        need.remove(x)
        if tag=='U':
            row=rows[ids[0]];assert x in row
            need.update(-l for l in row if l!=x)
        else:
            # Under the temporary opposite literal, a failed probe needs only premises outside that local trail.
            used=dependencies[x]
            need.update(used)
        kept.append([tag,x,*ids])
    assert need<=initial
    kept.reverse();checked=set(initial)
    for tag,lit,*ids in kept:
        if tag=='U':
            _,tmp=replay(checked,ids,False);assert tmp==checked|{lit};checked=tmp
        elif tag=='F':
            replay(checked|{-lit},ids,True);checked.add(lit)
        else:replay(checked,[lit],True)
    return kept

a.output.mkdir(exist_ok=True,parents=True);out={};stat=Counter();checks=[];sizes=[]
for line in a.trace.read_text().splitlines():
    tag,*v=line.split()
    if tag=='C':
        label=v[0];initial=set(map(int,v[1:]));known=set(initial);operations=[];dependencies={};stat['cases']+=1
    elif tag=='E':
        kept=finish(initial,operations)
        if kept is None:continue
        out[label]=kept;stat['closed']+=1
        choices=sum(t[0]=='F' for t in kept);n=sum(len(t)-2 for t in kept)+1
        sizes.append([label,n,choices]);stat['forced_literals']+=choices;stat['row_references']+=n
        stat['pure_unit_closures']+=choices==0
    elif tag=='U':
        lit,r=map(int,v);assert lit not in known and -lit not in known
        _,tmp=replay(known,[r],False);assert tmp==known|{lit};known.add(lit);operations.append([tag,lit,r])
    elif tag=='F':
        lit,*ids=map(int,v);assert lit not in known and -lit not in known
        used,_=replay(known|{-lit},ids,True);dependencies[lit]=used-{-lit};known.add(lit);operations.append([tag,lit,*ids])
    else:
        assert tag=='X';r,=map(int,v);replay(known,[r],True);operations.append([tag,r])
payload=json.dumps(out,separators=(',',':')).encode();(a.output/'proofs.json.xz').write_bytes(lzma.compress(payload,preset=7))
(a.output/'sizes.json').write_text(json.dumps(sizes,separators=(',',':'))+'\n')
digest=lambda b:hashlib.sha256(b).hexdigest()
record={'statistics':dict(stat),'inputs':{x.name:digest(x.read_bytes()) for x in [a.cnf,a.trace]},'witnesses_sha256':digest(payload),'archive_sha256':digest((a.output/'proofs.json.xz').read_bytes())}
(a.output/'summary.json').write_text(json.dumps(record,indent=2)+'\n')
print(stat)
