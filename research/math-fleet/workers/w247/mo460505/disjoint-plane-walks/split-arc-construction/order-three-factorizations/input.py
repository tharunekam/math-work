"""Emit every order-three orbit of admissible perfect matchings and its normalizer."""
from collections import defaultdict
from itertools import combinations, permutations, product
G=list(range(14));g=lambda x: 3*x%13 if x<13 else 13
def orb(x):return [x,g(x),g(g(x))]
def re(e):return tuple(sorted((g(e[0]),g(e[1]))))
fixed={tuple(sorted((j,(-j)%13))) for j in range(1,13)}|{(0,13)}
edges=[e for e in combinations(G,2) if e not in fixed]
order={};allorbs=[]
for e in edges:
 if e not in order:
  members=(e,re(e),re(re(e)))
  assert len(set(members))==3
  for a in members:order[a]=len(allorbs)
  allorbs.append(members)
assert len(allorbs)==28
candidates=defaultdict(list)
def match(left,mask,chosen):
 if not left:
  # Identify the three rotations but retain different relative phases for each shape.
  t=tuple(sorted(chosen));v=tuple(sorted(map(re,t)));w=tuple(sorted(map(re,v)))
  if t==min(t,v,w):candidates[mask].append(t)
  return
 x=left[0]
 for y in left[1:]:
  c=order.get((x,y))
  if c is not None and not mask>>c&1:match([j for j in left[1:] if j!=y],mask|(1<<c),chosen+[(x,y)])
match(G,0,[])
corbs=[];seen={0}
for c in range(1,13):
 if c not in seen:
  a=orb(c);corbs.append(a);seen.update(a)
# Enumerate the normalizer of <g> fixing the one invariant factor M0 as a set.
def perms():
 for e in (1,2):
  for sw in (False,True):
   for dest in permutations(corbs):
    for phases in product(range(3),repeat=4):
     h=[0]*14;h[0]=13 if sw else 0;h[13]=0 if sw else 13
     for a,b,phase in zip(corbs,dest,phases):
      for j,p in enumerate(a):h[p]=b[(e*j+phase)%3]
     if {tuple(sorted((h[x],h[y]))) for x,y in fixed}==fixed:yield e,h
def rotate_perm(h):return [g(x) for x in h]
N=[(e,h) for e,h in perms() if h==min(h,rotate_perm(h),rotate_perm(rotate_perm(h)))]
assert len(N)==96 and sum(e==1 for e,h in N)==48
matchings=[];shapes=[]
for k,matches in sorted(candidates.items()):
 for f in matches:matchings.append(f);shapes.append(k)
# Encode a matching as seven unordered physical edges rather than trusting symmetry metadata.
print(len(matchings),len(N))
for mask,M in zip(shapes,matchings):print(mask,*[14*x+y for x,y in M])
for e,h in N:print(e,*h)
