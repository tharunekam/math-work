"""Check the physical and contact bounds with Gaussian-integer pair weights."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from random import Random
import json


def norm(z):
    return int(z.real)**2 + int(z.imag)**2


def max_shift(weights, points):
    # Every nonempty weighted translate contains at least one support point.
    centers = {s-e for s in weights for e in points}
    return max((sum(weights.get(c+e,0) for e in points) for c in centers),default=0)


def random_checks():
    a = [0,1,4,13,32,71,124,218]
    triples = list(combinations_with_replacement(a,3))
    assert len({sum(t) for t in triples}) == len(triples)
    pairs = list(combinations_with_replacement(a,2))
    gaps = {x-y for x in a for y in a if x!=y}
    rng = Random(3312948)
    mixed = contacts = concentration = 0
    for turn in range(6):
        p = {uv:complex(rng.randrange(-2,3),rng.randrange(-2,3)) for uv in pairs}
        q = {uv:complex(rng.randrange(-2,3),rng.randrange(-2,3)) for uv in pairs}
        if turn%2==0:
            q = p
        hp,hq = sum(map(norm,p.values())),sum(map(norm,q.values()))
        ep={sum(x):norm(w) for x,w in p.items()}
        eq={sum(x):norm(w) for x,w in q.items()}
        corr=defaultdict(complex)
        for u,w in p.items():
            for v,z in q.items():
                corr[sum(u)-sum(v)] += w*z.conjugate()
        for E in [{-h for h in range(1,5)}|set(range(1,5)),{1,4,9,12,28},{-31,39,67,93},
                  {-124,-13,1,3,17,54},{-71,-32,-12,3,58,86}]:
            doubled={x+y for x in E for y in E}
            mp=Fraction(max_shift(ep,doubled),hp)
            mq=Fraction(max_shift(eq,{-s for s in doubled}),hq)
            abnormal=first=0
            for u in pairs:
                for v in pairs:
                    c=sum(x-y in E for x in set(u) for y in set(v))
                    w=norm(p[u])*norm(q[v])
                    first+=c*w
                    if c>=2:
                        su,sv=sum(u),sum(v)
                        assert su-sv in doubled or any(su-2*y in doubled for y in v) or any(2*x-sv in doubled for x in u)
                        abnormal+=w
                    contacts+=1
            prob_bound=2*mp+2*mq+min(mp,mq)
            assert abnormal<=hp*hq*prob_bound
            actual=sum(norm(corr[d]) for d in E & gaps)
            assert actual<=first<=hp*hq*(1+3*prob_bound)
            mixed+=1
        if q is p:
            for radius in [1,5,15,35,70]:
                local=max(sum(w for u,w in ep.items() if s<=u<=s+10*radius) for s in ep)
                observed=sum(norm(corr[d]) for d in gaps if abs(d)<=radius)
                eta=max(Fraction(0),1-Fraction(observed,hp**2))
                hit=max(sum(norm(w) for pair,w in p.items() if any(s<=v<=s+5*radius for v in pair)) for s in a)
                assert observed<=hp**2+15*hp*local
                assert Fraction(hit,hp)>=1-5*eta-87*Fraction(local,hp)
                concentration+=1
    return dict(mixedMasks=mixed,weightedContactTests=contacts,shortWindows=concentration)


def exact_star(m,n):
    # Consecutive powers of 4 are B3. The large gap between the two roles
    # isolates n distinct translates of the central cluster by >10L.
    H=m*n
    directed=m*(m-1)*n**2
    directed_ratio=Fraction(directed,H**2)
    physical_mass=Fraction(1,n)
    certified=1-5*(1-directed_ratio)-87*physical_mass
    assert certified>0 and directed_ratio==1-Fraction(1,m)
    return dict(centralSites=m,externalSites=n,coefficients=H,normalizedDirectedEnergy=str(directed_ratio),
                largestIntervalMass=str(physical_mass),guaranteedIncidentMass=str(certified))


if __name__ == '__main__':
    print(json.dumps(dict(exact=random_checks(),stars=[exact_star(41,2048),exact_star(83,4096)]),indent=2))
