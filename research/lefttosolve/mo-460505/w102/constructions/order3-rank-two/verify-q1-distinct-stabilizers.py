from itertools import product,combinations
from collections import Counter
F=range(3)
def dec(x,n): return tuple(x//3**i%3 for i in range(n))
def enc(x): return sum(a%3*3**i for i,a in enumerate(x))
def add(a,b): return tuple((x+y)%3 for x,y in zip(a,b))
def sub(a,b): return tuple((x-y)%3 for x,y in zip(a,b))
def neg(a): return tuple(-x%3 for x in a)
def direction(a): return min(a,neg(a))
def g(a):
 if len(a)==5:
  t,j,h,u,v=a;return (t,(j+t)%3,(h+j)%3,u,(v+u)%3)
 t,j,h,u,v,w=a;return (t,(j+t)%3,(h+j)%3,u,(v+u)%3,(w+v)%3)
def orbit(a):return frozenset((a,g(a),g(g(a))))
def p(a):return a[0],a[1],a[3],a[4]
def slot(a):return min(p(x) for x in orbit(a))
def lab(a):return a[0],a[3]
# normalized class 7, stabilizer direction (1,0), map (x,y)->(-y,x), delete second chain bottom
A=set()
for x in [1,4,16,82,328,583,83,332,590]:
 v=dec(x,6);A.add(tuple((-a)%3 for a in v[3:])+v[:2])
As={slot(x) for x in A}; labs={lab(x) for x in A}; assert len(As)==3 and labs=={(0,1),(0,2)}
O=sorted({tuple(sorted(orbit(a))) for a in product(F,repeat=5) if lab(a) in labs})
needed=sorted({slot(o[0]) for o in O}-As); assert len(needed)==3
choices=[[o for o in O if slot(o[0])==s] for s in needed];assert list(map(len,choices))==[3]*3
counts=Counter();reasons=[]
for os in product(*choices):
 B=set().union(*map(set,os)); assert len(B)==9
 counts['tested']+=1
 hist=Counter(sub(a,b) for a in A for b in B)
 if any(n not in (1,3) for n in hist.values()):counts['correlation']+=1;continue
 counts['correlation_pass']+=1
 blocksA=set();blocksB=set();failed=False
 for w,n in hist.items():
  if n!=3:continue
  X=frozenset(a for a in A if sub(a,w) in B);Y=frozenset(sub(a,w) for a in X)
  if all(sum(c)%3==0 for c in zip(*map(p,X))):failed=True;break
  if X in blocksA or Y in blocksB:failed=True;break
  blocksA.add(X);blocksB.add(Y)
 if failed:counts['block']+=1;continue
 counts['block_pass']+=1
 ds=Counter(direction(sub(a,b)) for a,b in combinations(B,2))
 if max(ds.values())>3:counts['three_lift']+=1;continue
 counts['three_lift_pass']+=1
 # all 27 physical lifts of three representatives, no normalization
 for digits in product(F,repeat=3):
  K=set().union(*(orbit(o[0]+(z,)) for o,z in zip(os,digits)))
  assert len(K)==9 and {x[:5] for x in K}==B
  counts['lifts_tested']+=1
  D={direction(sub(a,b)) for a,b in combinations(K,2)}
  if len(D)==36:counts['sidon_lifts']+=1
print('A slots:',sorted(As),'complement:',needed)
print(dict(counts))
assert counts['tested']==27 and counts['sidon_lifts']==0
