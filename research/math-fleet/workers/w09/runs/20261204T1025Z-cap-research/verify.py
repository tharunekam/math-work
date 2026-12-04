"""Independent stdlib verification of the eight-edge pure-long obstruction.

No symbolic algebra package or solver is used. Coefficient identities,
symmetry coverage and the rational-root theorem's candidate checks are exact.
"""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
from pathlib import Path
import json

Z=(0,0,0); X=({Z:F(0)},{Z:F(1)},{(1,0,0):F(1)},{(0,1,0):F(1)},{(0,0,1):F(1)})
def add(*ps):
    r={}
    for p in ps:
        for k,v in p.items():r[k]=r.get(k,F(0))+v
    return {k:v for k,v in r.items() if v}
def scale(p,c):return {k:c*v for k,v in p.items() if c*v}
def mul(p,q):
    r={}
    for k,v in p.items():
        for l,c in q.items():
            m=tuple(a+b for a,b in zip(k,l));r[m]=r.get(m,F(0))+v*c
    return {k:v for k,v in r.items() if v}
def evalpoly(p,x):return sum((v*x[0]**k[0]*x[1]**k[1]*x[2]**k[2] for k,v in p.items()),F(0))
def divisors(n):
    n=abs(n);assert n
    return [d for d in range(1,n+1) if n%d==0]

def main():
    j=json.loads((Path(__file__).parent/'certificate.json').read_text());E=tuple(map(tuple,j['edges']))
    assert E==tuple(e for e in combinations(range(5),2) if e not in {(1,2),(3,4)})
    # Compute graph automorphisms independently from all 120 permutations.
    from itertools import permutations
    A=[]
    for p in permutations(range(5)):
        ep=tuple(tuple(sorted((p[i],p[k]))) for i,k in E)
        if set(ep)==set(E):A.append(tuple(E.index(e)for e in ep))
    assert len(A)==8
    def canonical(s):return min(tuple(g*s[i] for i in a)for a in A for g in (1,-1))
    counts=Counter()
    for plus in combinations(range(8),4):
        s=tuple(1 if i in plus else -1 for i in range(8));counts[canonical(s)]+=1
    assert counts==Counter({tuple(row['signs']):row['orbit_size'] for row in j['cases']})
    identities=0;roots=[]
    for row in j['cases']:
        s=tuple(row['signs']);S=dict(zip(E,s));assert sum(s)==0
        eq=[]
        for i in range(1,5):
            nbr=[k for k in range(5)if tuple(sorted((i,k))) in S]
            assert len(nbr)==3
            terms=[]
            for k in nbr:
                term={Z:F(S[tuple(sorted((i,k)))])}
                for h in nbr:
                    if h!=k:term=mul(term,add(X[i],scale(X[h],-1)))
                terms.append(term)
            eq.append(add(*terms))
        eq.append(add(*(scale(add(X[i],X[k]),sgn)for (i,k),sgn in S.items())))
        polys=[]
        for cert in row['certificates']:
            p=add({tuple(k):F(c)for k,c in cert['polynomial']})
            actual=add(*(mul({tuple(m):F(c)},eq[i])for i,m,c in cert['combination']))
            assert p==actual;identities+=1;polys.append(p)
        pu,pv,pw=polys
        assert pu.pop((1,0,0))==1 and all(k[:2]==(0,0)for k in pu)
        assert pv.pop((0,1,0))==1 and all(k[:2]==(0,0)for k in pv)
        assert all(k[:2]==(0,0) and c.denominator==1 for k,c in pw.items())
        d=max(k[2] for k in pw);a=int(pw[(0,0,d)]);b=int(pw[Z]);assert a and b
        candidates={F(g*p,q)for p in divisors(b)for q in divisors(a)for g in (1,-1)}
        for w in sorted(candidates):
            if evalpoly(pw,(0,0,w)):continue
            u=-evalpoly(pu,(0,0,w));v=-evalpoly(pv,(0,0,w));xs=(F(0),F(1),u,v,w)
            if len(set(xs))<5:
                roots.append([list(s),str(w),'collision']);continue
            low_slots=[(abs(xs[i]-xs[k]),sgn)for (i,k),sgn in S.items()]
            assert len(set(low_slots))<len(low_slots), (s,xs)
            roots.append([list(s),str(w),'repeated same-orientation low slot'])
    print(json.dumps({'orbit_count':len(counts),'sign_patterns':sum(counts.values()),'verified_identities':identities,'rational_roots_rejected':roots},indent=2))
if __name__=='__main__':main()
