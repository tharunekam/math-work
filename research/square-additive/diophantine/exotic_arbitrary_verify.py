"""Reconstruct arbitrary right-hand extensions and test for full or marked natural square-additive rectangles."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import gzip,hashlib,json
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from exotic_d1 import edge
from transpose_search import rational_square

p=argparse.ArgumentParser(description=__doc__);p.add_argument('--prefix',type=Path,required=True)
o=p.parse_args();tag=o.prefix;source=Path(str(tag)+'.in');compressed=False
if not source.exists():source=Path(str(source)+'.gz');compressed=True
read=gzip.open if compressed else open
with read(source,'rt') as f:
    nodes=defaultdict(list)
    for row in f:
        i,side,j,z=row.split();group=nodes[int(i),side];assert len(group)==int(j);group.append(F(z))
records=json.loads(Path(str(tag)+'.index.json').read_bytes());rows={x['pair']:x for x in records}
raw=Path(str(tag)+'.raw');obs=defaultdict(dict);stats=[];shapes=[];witnesses=[];seen=set()
for line in raw.read_text().splitlines():
    kind,*xs=line.split();vals=list(map(int,xs));i=vals[0];left=nodes[i,'L'];right=nodes[i,'R']
    if kind=='common':
        _,j,*hits=vals
        assert len(hits)>=2 and hits==sorted(set(hits));assert all(edge(left[t],right[j]) for t in hits)
        obs[i][j]=hits;continue
    _,nl,nr,tested,ed,npos=vals;assert (nl,nr)==(len(left),len(right)) and npos==len(obs[i])
    stats.append(dict(pair=i,left=nl,right=nr,survivors=tested,edges=ed,common_right=npos))
# Cross-check an entire group without any residue filters.
spot=min(rows,key=lambda i:len(nodes[i,'L'])*len(nodes[i,'R']))
actual_edges=0;mm={}
for j,y in enumerate(nodes[spot,'R']):
    hits=[k for k,x in enumerate(nodes[spot,'L']) if edge(x,y)];actual_edges+=len(hits)
    if len(hits)>=2:mm[j]=hits
assert mm==obs[spot] and actual_edges==next(s['edges'] for s in stats if s['pair']==spot)
for i,report in obs.items():
    a,b=F(rows[i]['a']),F(rows[i]['b']);left=nodes[i,'L'];right=nodes[i,'R'];two=defaultdict(set);three=defaultdict(set)
    def emit(aa,bb):
        ar=[0 if x==0 else a/x for x in aa];bc=[a*x for x in bb]
        assert len(ar)==len(set(ar)) and len(bc)==len(set(bc)) and all(rational_square(u+v) for u in ar for v in bc)
        if len(ar)==len(bc)==5:
            pr=certificate(ar,bc);witnesses.append(pr);print('FIVE',json.dumps(pr),flush=True);return
        if len(ar)!=5:ar,bc=bc,ar
        key=tuple(sorted(ar)),tuple(sorted(bc))
        if key not in seen:
            seen.add(key);shapes.append(normalize(ar,bc,dict(source='D(1) unrestricted common extension on elliptically generated left side',
                         pair=i,raw_left=list(map(str,aa)),raw_right=list(map(str,bb)))))
    for j,hits in report.items():
        y=right[j]
        for k,l in combinations(hits,2):
            two[k,l].add(j)
            if rational_square(y/a):emit([0,a,b,left[k],left[l]],[0,a,b,y])
        for tr in combinations(hits,3):three[tr].add(j)
    for h,yp in two.items():
        for j,k in combinations(sorted(yp),2):emit([a,b,*[left[k] for k in h]],[0,a,b,right[j],right[k]])
    for tr,yp in three.items():
        ids=sorted(yp);emit([a,b,*[left[k] for k in tr]],[0,a,b,*[right[j] for j in ids[:2]]])
Path(str(tag)+'.seeds.json').write_text(json.dumps(shapes,indent=2)+'\n')
out=dict(native=stats,independent_complete_pair=spot,rectangles=len(shapes),witnesses=witnesses,raw_sha256=hashlib.sha256(raw.read_bytes()).hexdigest())
Path(str(tag)+'.result.json').write_text(json.dumps(out,indent=2)+'\n')
print('edges',sum(x['edges'] for x in stats),'marked',len(shapes),'full',len(witnesses))
