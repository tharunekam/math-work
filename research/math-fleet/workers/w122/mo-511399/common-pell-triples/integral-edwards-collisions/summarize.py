import sys,json
from fractions import Fraction
from collections import defaultdict,Counter
pairs=defaultdict(set);counts=[];records=0
for row in sys.stdin:
 q=row.split()
 if q[0]=='count':
  counts.append(list(map(int,q[1:])));continue
 assert q[0]=='pair'
 k,l,x,y,d,e=map(int,q[1:])
 h=Fraction(d,e);assert h==Fraction(k*k+l*l-1,k*k*l*l)==Fraction(x*x+y*y-1,x*x*y*y)
 pairs[h].update([(k,l),(x,y)]);records+=1
rich=[[str(h),sorted(ps)] for h,ps in sorted(pairs.items(),reverse=True) if len(ps)>=3]
out=dict(counts=counts,records=records,parameters=len(pairs),hist=dict(Counter(map(len,pairs.values()))),rich=rich, largest=max(max(max(x) for x in ps) for ps in pairs.values()))
assert sorted(k for low,high,stride,_,_ in counts for k in range(low,high+1,stride))==list(range(2,3201))
assert records==3213 and len(pairs)==3197
assert sum(x[3] for x in counts)==5228141914
assert len(out['rich'])==8 and out['hist']=={2:3189,3:8}
assert all(max(max(pair) for pair in pairs[h])*h<=1 for h in pairs if len(pairs[h])>=3)
print(json.dumps(out))