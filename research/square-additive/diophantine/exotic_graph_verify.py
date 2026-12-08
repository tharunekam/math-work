"""Reconstruct and check every near-grid and full witness in an exact D(1) elliptic neighbor graph."""
import argparse
import hashlib
import json,math
from collections import defaultdict,Counter
from fractions import Fraction as F
from pathlib import Path
from asymmetric_report import certificate
from catalog_external_seeds import normalize
from exotic_d1 import edge
from transpose_search import rational_square

p=argparse.ArgumentParser(description=__doc__);p.add_argument('--prefix',type=Path,required=True)
a=p.parse_args();prefix=a.prefix
inp=Path(str(prefix)+'.in');raw=Path(str(prefix)+'.raw');index=json.loads(Path(str(prefix)+'.index.json').read_bytes())
sources={r['pair']:r for r in index['pairs']};points=defaultdict(list)
for line in inp.read_text().splitlines():
    ip,j,el=line.split();i=int(ip);assert int(j)==len(points[i]);points[i].append(F(el))
seeds=[];witnesses=[];groups=[];near=Counter()
for line in raw.read_text().splitlines():
    kind,*ff=line.split();i,*xs=map(int,ff)
    s=sources[i];A,B=F(s['a']),F(s['b']);P=points[i]
    if kind=='group':
        n,possible,e,num=xs
        assert n==s['extra_vertices']==len(P) and near[i]==num and num<=e*(e+1)//2
        groups.append(dict(pair=i,vertices=n,survivors=possible,edges=e,rectangles=num))
        continue
    left=[A,B,P[xs[0]],P[xs[1]]];right=[A,B,*[P[j] for j in xs[2:]]]
    assert len(set(left))==4 and len(set(right))==len(right)
    assert all(edge(x,y) for x in left for y in right)
    rr=[F(0),*[A/x for x in left]];cc=[F(0),*[A*x for x in right]]
    assert all(rational_square(r+c) for r in rr for c in cc)
    if kind=='witness':
        w=certificate(rr,cc);witnesses.append(w); print('FIVE',json.dumps(w),flush=True)
    else:
        assert kind=='rectangle' and len(cc)==4
        near[i]+=1;seeds.append(normalize(rr,cc,dict(source='Strong rational D(1) concordant-forms elliptic graph',
            strong_pair=i,left=list(map(str,left)),right=list(map(str,right)))))
out=dict(groups=groups,rectangles=len(seeds),witnesses=witnesses,raw_sha256=hashlib.sha256(raw.read_bytes()).hexdigest(),
         input_sha256=hashlib.sha256(inp.read_bytes()).hexdigest())
Path(str(prefix)+'.seeds.json').write_text(json.dumps(seeds,indent=2)+'\n')
Path(str(prefix)+'.result.json').write_text(json.dumps(out,indent=2)+'\n')
print(len(groups),'pairs',sum(g['vertices'] for g in groups),'vertices',len(seeds),'rectangles',len(witnesses),'five')
