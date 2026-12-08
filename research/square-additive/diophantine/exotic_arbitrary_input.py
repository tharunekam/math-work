"""Generate unrestricted simultaneous extensions of the strong pair using each marked D(1) triple and unit-product quadruple."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
import json
import gzip,hashlib
from contextlib import nullcontext
from exotic_d1 import edge,extensions,h
from transpose_search import rational_square

p=argparse.ArgumentParser(description=__doc__);p.add_argument('--prefix',type=Path,required=True);p.add_argument('--out',type=Path,required=True)
p.add_argument('--bits',type=int,default=5000);p.add_argument('--digest-only',action='store_true');a=p.parse_args();src=json.loads(Path(str(a.prefix)+'.index.json').read_bytes())
ls=defaultdict(list)
of=Path(str(a.prefix)+'.in');inf=of.open() if of.exists() else gzip.open(str(of)+'.gz','rt')
with inf:
    for row in inf:
        i,j,x=row.split();assert int(j)==len(ls[int(i)]);ls[int(i)].append(F(x))
summary=[]
class DigestSink:
    def __init__(self):self.digest=hashlib.sha256()
    def write(self,text):self.digest.update(text.encode())
sink=DigestSink()
with (nullcontext(sink) if a.digest_only else Path(str(a.out)+'.in').open('w')) as f:
    for s in src['pairs']:
        i=s['pair'];A,B=F(s['a']),F(s['b'])
        X=set(ls[i]);X|={1/(A*B*x) for x in tuple(X)};X-={A,B}
        Y=set(X);Y.update(extensions([A,B]))
        for x in X:
            Y.update(extensions([A,B,x]))
            y=1/(A*B*x)
            assert edge(x,y) and edge(A,y) and edge(B,y)
            if x<y:Y.update(extensions([A,B,x,y]))
        Y={y for y in Y if y not in [A,B,0] and h(y)<=a.bits}
        assert all(edge(A,y) and edge(B,y) for y in Y)
        xx=sorted(X);yy=sorted(Y)
        for j,x in enumerate(xx):f.write(f'{i} L {j} {x}\n')
        for j,y in enumerate(yy):f.write(f'{i} R {j} {y}\n')
        summary.append(dict(pair=i,a=str(A),b=str(B),left=len(xx),right=len(yy)))
if a.digest_only:
    print(sink.digest.hexdigest());raise SystemExit(0)
Path(str(a.out)+'.index.json').write_text(json.dumps(summary,indent=2)+'\n')
print('graph vertex totals',sum(v['left'] for v in summary),sum(v['right'] for v in summary))
