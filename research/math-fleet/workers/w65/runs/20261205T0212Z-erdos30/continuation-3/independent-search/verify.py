"""Independent replay of all positive witnesses, with exact unrestricted phases on each retained reservoir."""
import json
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from math import gcd
from search import bose

ROOT=Path(__file__).parent
def distinct(xs):
    sums=[a+b for i,a in enumerate(xs) for b in xs[i:]]
    return len(sums)==len(set(sums)) and len(xs)==len(set(xs))


@lru_cache(None)
def all_translates(q):
    v=q*q-1;D=bose(q);classes={}
    for u in range(1,v):
        if gcd(u,v)>1:continue
        shapes=tuple(sorted({sum(1<<((sign*u*x+t)%v) for x in D)
                             for sign in (-1,1) for t in range(v)}))
        classes.setdefault(shapes,u)
    return list(classes)


def reservoir(study,z):
    m,q=study['m'],study['chart_field'];v=q*q-1
    a=z['source'];N=4*m*m
    assert distinct(a) and min(a)>=0 and max(a)<N
    sn=[]
    for j in range(4):
        ys=[y%v for y in a if j*m*m<=y<(j+1)*m*m]
        cs=[ys.count(i) for i in range(v)]
        sn.append([sum(1<<k for k,num in enumerate(cs) if num>=level) for level in range(1,max(cs,default=0)+1)])
    tables=[]
    for masks in all_translates(q):
        tables.append([max(sum((x&mask).bit_count() for x in masks_j) for mask in masks) for masks_j in sn])
    assert z['common']==max(map(sum,tables))
    assert z['independent']==sum(max(col) for col in zip(*tables))
    D=bose(q)
    for label in ('common','independent'):
        retained=[]
        for j,c in enumerate(z[label+'_witness']):
            assert set(c['marks'])<=set(a)
            assert all(j*m*m<=x<(j+1)*m*m and (x-c['translate'])%v in
                       {c['sign']*c['unit']*d%v for d in D} for x in c['marks'])
            retained.extend(c['marks'])
        assert distinct(retained) and len(retained)==z[label]


def replay_cover():
    z=json.loads((ROOT/'cover.json').read_text());q=z['q'];xs=z['source'];V=q*q-1
    chartclasses=all_translates(q);n=len(xs);full=(1<<n)-1
    assert distinct(xs) and min(xs)>=0 and max(xs)<144
    best_by_class=[]
    for masks in chartclasses:
        opts=set()
        for mask in masks:
            sites=sum(1<<i for i,x in enumerate(xs) if mask>>(x%V)&1)
            for a in range(0,144):
                win=sum(1<<i for i,x in enumerate(xs) if a<=x<a+36)
                if win&sites:opts.add(win&sites)
        opts=sorted(opts,key=int.bit_count,reverse=True)
        cover={0}
        for _ in range(4):
            cover|={m|opt for m in cover for opt in opts}
        best_by_class.append(max(m.bit_count() for m in cover))
    assert max(best_by_class)==z['common']==12
    D=bose(q);seen=set()
    for c in z['charts']:
        assert all(c['window']<=x<c['window']+36 and x%V in
                   {(c['sign']*c['unit']*d+c['phase'])%V for d in D} for x in c['marks'])
        seen.update(c['marks'])
    assert seen==set(xs)
    return best_by_class


def main():
    pilot=json.loads((ROOT/'pilot.json').read_text())
    checks=0
    for r in pilot:
        for y in r['examples'].values():
            reservoir(r,y);checks+=1
    large=json.loads((ROOT/'twenty.json').read_text())
    for row in large:
        reservoir(dict(m=10,chart_field=row['chart_field']),row['best'])
        assert sum(row['histogram'].values())==row['distinct_parents']*row['translations_per_parent']
    direct=[]
    for q in [5,7]:
        for l in (ROOT/f'direct-{q}.jsonl').read_text().splitlines():
            z=json.loads(l);D=bose(q);V=q*q-1
            for k in ['common','independent']:
                xs=z[k]['marks'];u=z[k]['signed_units']
                assert distinct(xs) and 0<=min(xs)<=max(xs)<144
                assert all((x-z['phases'][x//36])%V in {u[x//36]*d%V for d in D} for x in xs)
            direct.append((q,z['trial'],len(z['common']['marks']),len(z['independent']['marks'])))
    print(json.dumps(dict(checked_reservoir_witness_pairs=checks,
                          checked_exact_400_site_witness_pairs=len(large),direct_witness_pairs=len(direct),
                          strict_direct_trials=sum(c<d for a,b,c,d in direct),
                          maximum_covered_by_each_common_class=replay_cover()),indent=2))

if __name__=='__main__':main()
