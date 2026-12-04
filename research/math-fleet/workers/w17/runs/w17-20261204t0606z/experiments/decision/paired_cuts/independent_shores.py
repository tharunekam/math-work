"""Enumerate disjoint independent cut pairs and check their exact costs on specified weights."""
from fractions import Fraction
import json
N=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
V=range(16)
def members(s):return [i for i in V if (s>>i)&1]
ind=[s for s in range(65536) if all(not(s&N[i]) for i in members(s))]
pairs=[(a,b) for a in ind for b in ind if a<b and not a&b]
maximal=[(a,b) for a,b in pairs if all((a|b)>>i&1 or a&N[i] and b&N[i] for i in V)]
def evaluate(w):
    d=sum(w); m=lambda s:sum(w[i] for i in members(s));deg=[m(n) for n in N]
    q=sum(w[i]*deg[i] for i in V);f={s:q-2*sum(w[i]*deg[i] for i in members(s)) for s in ind}
    costs,a,b=min((max(f[a],f[b]),a,b) for a,b in maximal)
    assert costs==min(max(f[a],f[b]) for a,b in pairs)
    for s in (a,b):
        assert f[s]==sum(w[i]*w[j] for i in V for j in members(N[i]) if (s>>i&1)==(s>>j&1))
    assert 5*max(map(m,ind))<=2*d
    return {'weights':w,'denominator':d,'masks':[a,b],'masses':[str(Fraction(m(s),d)) for s in (a,b)],'paired_endpoint_costs':[str(Fraction(f[s],d*d)) for s in (a,b)],'both_cheap':25*costs<=2*d*d}
if __name__=='__main__':
    samples=[[1]*16,[32,12,52,1,293,14,1,205,35,367,50,106,143,228,72,389],[12588,4574,1143,47761,3877,126,40037,2,56186,41181,5560,1871,17731,53195,126,42]]
    print(json.dumps({'unordered_disjoint_pairs':len(pairs),'simultaneously_maximal_pairs':len(maximal),'different_shores':len(set(x for ab in maximal for x in ab)),'results':list(map(evaluate,samples)),'target_verified':False},indent=2))
