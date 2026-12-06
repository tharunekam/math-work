from itertools import product, combinations
from collections import Counter
F=range(3); H=list(product(F,repeat=3)); J=list(product(F,repeat=2)); zero=(0,0); z3=(0,0,0)
def add(*vs): return tuple(sum(t)%3 for t in zip(*vs))
def mul(s,v): return tuple(s*x%3 for x in v)
def proj(v): return min(v,mul(2,v))
def lift(v):return (*v,0)
def enc(v):return sum(x*3**(len(v)-1-i) for i,x in enumerate(v))
P=sorted({proj(v) for v in H if v!=z3}); Q=[q for q in combinations(P,4) if all(proj(add(x,y)) not in q and proj(add(x,mul(2,y))) not in q for x,y in combinations(q,2))]
assert len(Q)==234
mats=[]
for a,b in product(J,repeat=2):
 if len({add(mul(x,a),mul(y,b)) for x,y in J})!=9:continue
 for u in J:
  for s in (1,2):
   mats.append({v: (*add(mul(v[0],a),mul(v[1],b),mul(v[2],u)),v[2]*s%3) for v in H})
assert len(mats)==864
remain=set(Q); reps=[]
while remain:
 q=min(remain); orbit={tuple(sorted(proj(M[x]) for x in q)) for M in mats}; assert orbit<=remain; remain-=orbit;reps.append((q,len(orbit),sum(x[2]==0 for x in q)))
print('quadrangle orbits',[(tuple(map(enc,q)),n,k) for q,n,k in reps]);assert sorted((n,k) for _,n,k in reps)==[(54,0),(72,1),(108,2)]
T=sorted({proj(x) for x in J if x!=zero}); B=[(-t[1]%3,t[0]) for t in T]
def binom(u):return u*(u-1)//2%3
def orbit_j(i,v,u):return add(mul(u,T[i]),mul(v,B[i]))
def orbit_h(i,v,u):return lift(add(mul(binom(u),T[i]),mul(u*v,B[i])))
checks=0
for i in range(4):
 a=lift(T[i]);b=lift(B[i]);
 for v in F:
  # All-distinct u with same v generate the contribution a; equal u produce zero.
  for us in product(F,repeat=3):
   if add(*(orbit_j(i,v,u) for u in us))!=zero:continue
   assert add(*(orbit_h(i,v,u) for u in us))==(z3 if len(set(us))==1 else a)
   checks+=1
 for vs in ((0,1,2),(2,1,0),(1,2,0)):
  contribs={add(*(orbit_h(i,v,u) for v,u in zip(vs,us))) for us in product(F,repeat=3) if add(*(orbit_j(i,v,u) for v,u in zip(vs,us)))==zero}
  assert contribs=={z3,add(a,b),add(a,mul(2,b))};checks+=1
print('same-chart formula checks',checks)
checks=0;image=Counter()
for inds in combinations(range(4),3):
 lambdas=[s for s in product((1,2),repeat=3) if s[0]==1 and add(*(mul(k,T[i]) for i,k in zip(inds,s)))==zero];assert len(lambdas)==1;lam=lambdas[0]
 for vs in product(F,repeat=3):
  uss=[us for us in product(F,repeat=3) if add(*(mul(k,orbit_j(i,v,u)) for i,k,v,u in zip(inds,lam,vs,us)))==zero];assert len(uss)==3
  assert len({tuple((u+r)%3 for u in uss[0]) for r in F}&set(uss))==3
  vals={mul(2,add(*(mul(k,orbit_h(i,v,u)) for i,k,v,u in zip(inds,lam,vs,us)))) for us in uss};assert len(vals)==1;val=vals.pop();assert val[2]==0;image[(inds,enc(val))]+=1;checks+=1
print('cross-chart cell triples',checks,'forbidden corrections histograms',[(inds,sorted((v,n) for (inds1,v),n in image.items() if inds==inds1)) for inds in combinations(range(4),3)])
