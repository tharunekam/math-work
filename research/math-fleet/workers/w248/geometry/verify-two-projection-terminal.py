"""Enumerate every symmetric set compatible with two given primitive-column marginals."""
from collections import Counter
from fractions import Fraction
from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import json

spec=spec_from_file_location('transport',Path(__file__).with_name('verify-first-column-transport.py'))
transport=module_from_spec(spec)
spec.loader.exec_module(transport)


def possible_sets(n,first,second):
    def reduce(matrix):
        return tuple(t%n for t in matrix)
    def twists(a,b,c,d):
        return [(a,b,c,d),(d,-b,-c,a),(a,-b,-c,d),(d,b,c,a)]
    potential={(a,b,c,d) for a,c in first for b,d in second if (a*d-b*c)%n==1}
    covered=set()
    orbits=[]
    for matrix in sorted(potential):
        if matrix in covered:
            continue
        a,b,c,d=matrix
        group=twists(a,b,c,d)
        if c!=0 or a not in (1,n-1):
            group+=twists(-a,-b,-c,-d)
        orbit={reduce(z) for z in group}
        covered.update(orbit)
        if orbit<=potential:
            orbits.append(orbit)
    indices=[(0,v) for v in first]+[(1,v) for v in second]
    total=[(first if side==0 else second)[v] for side,v in indices]
    where={key:i for i,key in enumerate(indices)}
    coeff=[{} for _ in total]
    for j,orbit in enumerate(orbits):
        for a,b,c,d in orbit:
            for side,v in [(0,(a,c)),(1,(b,d))]:
                eq=coeff[where[(side,v)]]
                eq[j]=eq.get(j,0)+1
    def solve(values):
        while True:
            changed=False
            for eq,t in zip(coeff,total):
                pending=[(j,w) for j,w in eq.items() if values[j]<0]
                need=t-sum(w for j,w in eq.items() if values[j]==1)
                available=sum(w for _,w in pending)
                if not 0<=need<=available:
                    return
                for j,w in pending:
                    no=w>need
                    yes=w>available-need
                    if no and yes:
                        return
                    if no or yes:
                        values[j]=int(yes)
                        changed=True
                        break
                if changed:break
            if not changed:break
        if -1 not in values:
            yield set().union(*(orbit for orbit,v in zip(orbits,values) if v))
            return
        j=values.index(-1)
        for value in (0,1):
            child=values.copy()
            child[j]=value
            yield from solve(child)
    yield from solve([-1]*len(orbits))


def exterior(X,n):
    right=set()
    left=set()
    for a,b,c,d in X:
        for z in [(a,b+a,c,d+c),(a,b-a,c,d-c),(b,-a,d,-c),(-b,a,-d,c)]:
            right.add(tuple(t%n for t in z))
        for z in [(a+c,b+d,c,d),(a-c,b-d,c,d),(-c,-d,a,b),(c,d,-a,-b)]:
            left.add(tuple(t%n for t in z))
    return len((left|right)-X),len(right-X)


def main():
    marginals={}
    for name in transport.FILES:
        for line in (transport.DATA/name).read_text().splitlines():
            r=json.loads(line)
            n=r['n']
            if n<5 or n%2==0:continue
            assert len(r['matrices'])==r['terminal']
            projections=(Counter((a,c) for a,_,c,_ in r['matrices']),
                         Counter((b,d) for _,b,_,d in r['matrices']))
            if n in marginals:assert marginals[n]==projections
            marginals[n]=projections
    rows=[]
    for n,(first,second) in sorted(marginals.items()):
        bounds=[exterior(X,n) for X in possible_sets(n,first,second)]
        assert bounds
        bilateral,ordinary=zip(*bounds)
        rows.append(dict(n=n,terminal=sum(first.values()),candidates=len(bounds),
                         min_bilateral=min(bilateral),max_bilateral=max(bilateral),
                         min_right=min(ordinary),max_right=max(ordinary)))
    summary=dict(levels=len(rows),unique=sum(r['candidates']==1 for r in rows),
                 all_candidates=sum(r['candidates'] for r in rows),
                 min_bilateral=str(min(Fraction(r['min_bilateral'],r['terminal']) for r in rows)),
                 min_right=str(min(Fraction(r['min_right'],r['terminal']) for r in rows)),
                 bilateral_at_least_three=sum(r['min_bilateral']>=3*r['terminal'] for r in rows))
    assert summary==dict(levels=187,unique=160,all_candidates=766,min_bilateral='16/7',
                         min_right='11/7',bilateral_at_least_three=171)
    print(json.dumps(dict(summary=summary,rows=rows),sort_keys=True,separators=(',',':')))


if __name__=='__main__':
    main()
