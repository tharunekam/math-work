"""Independent finite group operations on the relations, testing membership in nG without canonical quotient tables."""
from pathlib import Path
import json,itertools,math
H=Path(__file__).resolve().parent
def arithmetic(dat,n,coeffs):
 size,co,relord,rrel,gs,pts=dat
 bases=[math.prod(relord[:j])for j in range(len(relord))];count=math.prod(relord);assert size==co*count
 def lift(k):return [(k//b)%o for b,o in zip(bases,relord)]
 rel=[lift(v)for v in rrel]
 def normal(v):
  v=list(v)
  for i in reversed(range(len(v))):
   quo,rem=divmod(v[i],relord[i]);v[i]=rem
   for j in range(i):v[j]+=quo*rel[i][j]
  return tuple(v)
 multiples={normal([n*z for z in lift(i)])for i in range(count)}
 vals={w:normal([sum(a*lift(j)[i]for a,j in zip(w,gs)) for i in range(len(relord))])for w in coeffs}
 pts={(t,z):lift(j)for t,z,j in pts}
 def test(w,point):return normal([v-k for v,k in zip(vals[w],pts[point])])in multiples
 return test
d=json.loads((H/'cert72.json').read_text());V=list(map(tuple,json.loads((H/'prime829.json').read_text())['survivors']));W=[tuple(a+3*b for a,b in zip((2,0,1,1),h))for h in itertools.product(range(3),repeat=4)];allbits=(1<<(16*81))-1;live=allbits;res=[]
for row in d['tables']:
 pts=set(map(tuple,row['joined']));Vtab=arithmetic(row['jacobian2'],16,V);Wtab=arithmetic(row['jacobian3'],9,W);partition={v:{pt for pt in pts if Vtab(v,pt)}for v in V};part={w:{pt for pt in pts if Wtab(w,pt)} for w in W};bits=sum(1<<i for i,(v,w)in enumerate(itertools.product(V,W))if partition[v]&part[w]);live&=bits;res.append([row['prime'],hex(bits),live.bit_count()])
ans=[(v,w)for i,(v,w)in enumerate(itertools.product(V,W))if live>>i&1];assert sorted(ans)==sorted((tuple(v),tuple(w))for v,w in d['survivors'])
assert live==sum(1<<(81*j+2)for j in range(16)) and len(set(W))==81
print(json.dumps(dict(rows=res,intersection=hex(live),ternary=sorted(set(w for v,w in ans)),v2_count=len(set(v for v,w in ans)),mod72=[2,0,1,70],original_solved=False),indent=2))
