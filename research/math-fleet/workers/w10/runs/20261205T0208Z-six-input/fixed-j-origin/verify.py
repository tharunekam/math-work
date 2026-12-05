"""Bind independent model census, every small mark and all saved Pell ordinates."""
from collections import Counter
from fractions import Fraction
from itertools import chain
from math import gcd, isqrt, prod
from pathlib import Path
import gzip
import json

from search import BASE, HERE, root_configs


def exact_sqrt(r):
    return r>=0 and isqrt(r.numerator)**2==r.numerator and isqrt(r.denominator)**2==r.denominator


def twist_control(abc,O,ratio,indices):
    originals=json.loads((BASE/'literature/campbell-chords/curves.json').read_bytes())
    matches=[]
    for i in indices:
        row=originals[i-1]; roots=list(map(Fraction,row['roots']))
        if (roots[1]-roots[0])/(roots[2]-roots[0])==ratio:
            start,finish=roots[0],roots[2]
        else:
            start,finish=roots[2],roots[0]
        def F(q):return sum(int(c)*q**j for j,c in enumerate(row['F']))
        def old(x):return start+(finish-start)*(1+abc[0]*x)*O/ratio.denominator
        f=F(old(0))
        assert f and all(F(old(x))==f*prod(1+a*x for a in abc) for x in (1,2,3,4))
        if exact_sqrt(f):matches.append(i)
    return matches


def load_records(name):
    with gzip.open(HERE/name,'rt') as f:
        return {tuple(r['abc']):r for r in map(json.loads,f)}


def main():
    cfg=root_configs()
    originals=json.loads((BASE/'literature/campbell-chords/curves.json').read_bytes())
    twist_constants={}
    for ratio,indices in cfg.items():
        twist_constants[ratio]=[]
        for i in indices:
            row=originals[i-1]; w=list(map(Fraction,row['roots']))
            span=w[2]-w[0]
            if (w[1]-w[0])/span!=ratio:span=-span
            coefficient=int(row['F'][-1])*(span/ratio.denominator)**3
            twist_constants[ratio].append((i,coefficient))
    asets={}
    small={}
    with gzip.open(HERE/'independent-replay.tsv.gz','rt') as f:
        for l in f:
            B,C,a,b,c,*X=map(int,l.split())
            k=(a,b,c)
            assert k not in asets and gcd(*k)==1 and 0<a<b<c
            f0=Fraction(C*c*(b-a),b*(c-a)); assert f0==B
            asets[k]=Fraction(B,C)
            small[k]=X
    assert set(asets.values())==set(cfg)
    low={}
    for file in ('low32.jsonl.gz','mid128.jsonl.gz','mid512.jsonl.gz'):
        batch=load_records(file)
        assert set(low).isdisjoint(batch)
        low.update(batch)
    assert set(low)=={k for k in asets if k[0]<=512}
    high=load_records('high-anchored.jsonl.gz')
    with (HERE/'high-seeds.tsv').open() as f:
        seeds={tuple(t[:3]):t[3:] for t in (list(map(int,l.split())) for l in f)}
    assert seeds=={k:x for k,x in small.items() if k[0]>128 and x}
    assert set(seeds)==set(high)
    q=json.loads((HERE/'high-sieve.json').read_bytes())
    byratio={str(r):dict(Counter(len(x) for k,x in small.items() if k[0]>128 and asets[k]==r)) for r in cfg}
    byratio={r:{str(n):v for n,v in d.items()} for r,d in byratio.items()}
    assert byratio==q['by_ratio']
    old210={tuple(r['abc']) for r in json.loads((BASE/'chebyshev/prior-models.json').read_bytes())['models']}
    relevant=[]
    twist_counts=Counter()
    for (a,b,c),r in asets.items():
        O=Fraction(r.numerator*b,b-a)
        D=O*(O-r.numerator)*(O-r.denominator)
        key='source_Q_isomorphic' if any(exact_sqrt(D*t) for _,t in twist_constants[r]) else 'nontrivial_twist_of_each_source'
        twist_counts[key]+=1
    for k,row in chain(low.items(),high.items()):
        if row['status'] not in ('completed','inherited'):
            assert row['status']=='budget_skipped'
            continue
        r=asets[k]
        assert r==Fraction(row['ratio']) and row['sources']==cfg[r]
        O=Fraction(row['O']);a,b,c=k
        assert a*O==b*(O-r.numerator)==c*(O-r.denominator)
        points=row['marks']
        assert len({v[0] for v in points})==len(points)
        for x,y in points:assert x>0 and y>0 and y*y==prod(1+t*x for t in k)
        limit=1024 if a<=128 else 16384
        assert [x for x,y in points if x<=limit]==small[k]
        if len(points)>=2:
            relevant.append(dict(abc=k,marks=points,O=str(O),ratio=str(r),
                                 source_curve_Q_isomorphic=twist_control(k,O,r,cfg[r]),
                                 in_prior210=k in old210))
    def stats(rows):
        return dict(total=len(rows),status=dict(Counter(r['status'] for r in rows.values())),
                    histogram=dict(Counter(len(r['marks']) for r in rows.values() if 'marks' in r)))
    out=dict(primitive_root_ratios={str(r):v for r,v in sorted(cfg.items())},
             low_slope_1_to_512_10pow100=stats(low),high_first_mark_10pow120=stats(high),
             independently_replayed_models=len(asets),source210_model_overlaps=sorted(old210.intersection(asets)),
             Q_twist_status_measured_over_whole_slope_range=twist_counts,
             all_six=[r for r in relevant if len(r['marks'])>=6],models_with_two_or_more=relevant,
             high_slope_small_mark_scan=q['model_counts'],
             unresolved=[r for r in low.values() if 'marks' not in r])
    print(json.dumps(out,indent=2))

if __name__=='__main__':main()
