from fractions import Fraction
from math import gcd, prod
from sympy import factorint, n_order
from random import Random
rng=Random(308734)
# New check: exact prime-order groups; no root representation experiments.
groups={}
for q in [3,5,7,11,13,17,19,23,29,31]:
    ps=[int(p) for p in factorint(9**q-1) if p%4==3 and n_order(9,p)==q]
    assert len(ps)<q and all(p>=2*q+1 for p in ps)
    groups[q]=ps
print('PRIME_ORDER_GROUPS',groups)
# Mod 27 selector, all dyadic coefficient pairs and all input residues.
c=0
for n in range(27):
  for u in [1,4,16]:
    for v in [1,4,16]:
      ds=[d for d in range(1,10) if (v*pow(25,d,27)-(n-9))%27==0] if n%3==1 else [1]
      assert len(ds)==1
      for b in range(2,12):
        for d in [ds[0],ds[0]+9]:
          m=(n-u*pow(9,b,27)-v*pow(25,d,27))%27
          assert (m%3!=0 if n%3!=1 else m==9)
          c+=1
print('MOD27_SELECTOR',c)
# For every actual prime in the small groups, one bad residue at most;
# random inputs plus deliberately planted collisions, all in modular arithmetic.
c=0
for q,ps in groups.items():
  for p in ps:
    for _ in range(64):
      u,v=rng.choice([1,4,16]),rng.choice([1,4,16]); d=rng.randrange(1,100)
      a=rng.randrange(q)
      n=(u*pow(9,a,p)+v*pow(25,d,p))%p if _%2 else rng.randrange(p)
      hits=[b for b in range(q) if (u*pow(9,b,p)+v*pow(25,d,p)-n)%p==0]
      assert len(hits)<=1
      if _%2: assert hits==[a]
      c+=1
print('ONE_BAD_RESIDUE',c)
# Independent direct counting of conditional projection formula: synthetic
# nonempty residue sets, arbitrary interval start, full blocks of their period,
# and arbitrary noncoprime test order h.  Exact rational comparison.
c=0
for _ in range(1200):
    qs=rng.choice([[3],[3,5],[3,5,7],[3,5,7,11]])
    L=prod(qs); B=L*rng.randrange(1,4); start=rng.randrange(-20,30)
    good={q:set(rng.sample(range(q),rng.randrange(1,q+1))) for q in qs}
    h=rng.randrange(1,150); a=rng.randrange(h)
    N=prod(map(len,good.values()))*B//L
    A=0; hits=0
    for b in range(start,start+B):
        if all(b%q in good[q] for q in qs):
            A+=1; hits+=b%h==a
    assert A==N
    g=gcd(h,L)
    C=prod((Fraction(q,len(good[q])) for q in qs if h%q==0),start=Fraction(1))
    bound=(Fraction(1,h)+Fraction(L,g*B))*C
    assert Fraction(hits,A)<=bound
    c+=1
print('CONDITIONAL_PROJECTION',c)
