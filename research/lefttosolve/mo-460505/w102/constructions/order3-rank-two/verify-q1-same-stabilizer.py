from itertools import product,combinations
from collections import Counter
F=range(3)
def dec(x): return tuple(x//3**i%3 for i in range(6))
def sub(a,b): return tuple((x-y)%3 for x,y in zip(a,b))
def neg(a): return tuple(-x%3 for x in a)
def direction(a): return min(a,neg(a))
def g(a):
 t,j,h,u,v,w=a;return (t,(j+t)%3,(h+j)%3,u,(v+u)%3,(w+v)%3)
def orbit(a):return frozenset((a,g(a),g(g(a))))
def p(a):return a[0],a[1],a[3],a[4]
def slot(a):return min(p(x) for x in orbit(a))
def lab(a):return a[0],a[3]
def directions(K):return {direction(sub(a,b)) for a,b in combinations(K,2)}
for cls,rep in [(4,[1,4,16,27,108,432,88,343,589]),(5,[1,4,16,27,108,432,91,337,592]),(7,[1,4,16,82,328,583,83,332,590])]:
 A={dec(x) for x in rep};As={slot(x) for x in A}; labs={lab(x) for x in A}; D=directions(A);assert len(D)==36 and len(As)==3 and len(labs)==2
 O=sorted({tuple(sorted(orbit(a))) for a in product(F,repeat=6) if lab(a) in labs})
 needed=sorted({slot(o[0]) for o in O}-As);assert len(needed)==3
 choices=[[o for o in O if slot(o[0])==s] for s in needed];assert list(map(len,choices))==[9]*3
 cnt=Counter();first=None
 for os in product(*choices):
  B=set().union(*map(set,os));assert len(B)==9;cnt['tested']+=1
  d=directions(B)
  if len(d)!=36:cnt['not_sidon']+=1;continue
  if d&D:cnt['direction_collision']+=1;continue
  cnt['pass']+=1
  if first is None:first=sorted(B)
 print(cls,dict(cnt),'first',first)
