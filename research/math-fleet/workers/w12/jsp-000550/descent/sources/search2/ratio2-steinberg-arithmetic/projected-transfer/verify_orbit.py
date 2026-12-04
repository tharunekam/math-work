"""Identify the unique degree-sixteen relative norm with the Steinberg transfer."""
from itertools import combinations,permutations
from functools import reduce
from operator import xor
import json

pair=list(combinations(range(6),2))
match=sorted(m for m in combinations(pair,3) if len(set(sum(m,())))==6)
pent=sorted(m for m in combinations(range(15),5) if len({p for j in m for p in match[j]})==15)
flags=[(j,p) for j,m in enumerate(match) for p in m]
acts=[]
for g in permutations(range(6)):
    pi=lambda p:tuple(sorted(g[i] for i in p))
    ia=[match.index(tuple(sorted(pi(p) for p in m))) for m in match]
    oa=[pent.index(tuple(sorted(ia[k] for k in t))) for t in pent]
    aa=[6*g[i]+oa[j] for i in range(6) for j in range(6)]
    ff=[flags.index((ia[j],pi(p))) for j,p in flags]
    # A permutation fixing one letter and having order five is a five-cycle.
    isfive=sum(i==j for i,j in enumerate(g))==1 and all(g[g[g[g[g[i]]]]]==i for i in range(6))
    acts.append((aa,ff,isfive))
def compose(ap,bp):
    return [reduce(xor,(ap[i] for i in range(len(ap)) if z>>i&1),0) for z in bp]
T=[]
for j in range(45):
    stab=[a for a,f,s in acts if f[j]==j]
    orb={tuple(sorted({a[k] for a in stab})) for k in range(36)}
    assert sorted(map(len,orb))==[4,8,8,16]
    big=next(t for t in orb if len(t)==16)
    T.append(sum(1<<k for k in big))
U=[sum(((m>>k)&1)<<j for j,m in enumerate(T)) for k in range(36)]
P36=[reduce(xor,(1<<a[k] for a,f,t in acts if t),0) for k in range(36)]
P45=[reduce(xor,(1<<f[k] for a,f,t in acts if t),0) for k in range(45)]
assert compose(U,T)==P45 and compose(T,U)==P36
assert compose(P36,T)==T and compose(P45,U)==U
for m in U:
    assert all(sum((m>>j)&1 for j,(_,q) in enumerate(flags) if q==p)%2==0 for p in pair)
print(json.dumps({'field_degree':36,'marked_degree':45,'stabilizer_size':len(stab),
                  'relative_degrees':[4,8,8,16],'row_weights':sorted(set(v.bit_count() for v in U)),
                  'column_weights':sorted(set(v.bit_count() for v in T)),
                  'five_cycles':sum(t for a,f,t in acts),'pair_norm_parities_zero':True,
                  'both_projection_compositions_verified':True},indent=2))
