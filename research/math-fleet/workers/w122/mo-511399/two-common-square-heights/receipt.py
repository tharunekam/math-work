"""Check output coverage, all retained integer roots, and the regular-input observation."""
from collections import Counter
import gzip
from hashlib import sha256
from itertools import combinations
import json
from math import comb, gcd, isqrt, prod
from pathlib import Path

here = Path(__file__).resolve().parent


def rows(name):
    with gzip.open(here/(name+'.jsonl.gz'), 'rt') as stream:
        return [json.loads(line) for line in stream]


pairs = rows('heights64')
assert [(u,v) for u,v,_ in pairs] == list(combinations(range(1,65),2))
for u,v,aa in pairs:
    assert aa == sorted(set(aa))
    assert all(0 < a <= 10**30 and all(isqrt(1+a*t)**2==1+a*t for t in (u,v)) for a in aa)
out = {'height_pairs': len(pairs), 'distinct_coefficients': len({a for _,_,aa in pairs for a in aa}),
       'triple_occurrences': sum(comb(len(aa),3) for _,_,aa in pairs)}
assert out['triple_occurrences'] == 641326
scan = rows('marks8192')
assert len(scan)==len(pairs)
assert sum(r['triples_tested'] for r in scan)==out['triple_occurrences']
out['direct_survivor_root_checks'] = sum(r['additional_root_checks'] for r in scan)
for r,(u,v,_) in zip(scan,pairs):
    assert r['fixed_heights']==[u,v]
    for coeff, marks in r['more']:
        assert all(y*y==prod(1+a*x for a in coeff) for x,y in marks)
out['merged_small_window'] = json.loads((here/'merge.log').read_text())
known = {}
for name in ('projected','chords','halves','chord-projected'):
    data = rows(name)
    if name.endswith('projected'):
        counts = Counter((r['status'],len(r.get('marks',[]))) for r in data)
        out[name] = {'models':len(data), 'status_by_mark_count':{f'{a}:{b}':n for (a,b),n in counts.items()},
                     'norm_records':sum(r.get('norms',0) for r in data)}
        for r in data:
            if r['status']=='completed':
                assert int(r['bound'])==10**300
                points = dict(r['marks'])
                assert len(points)==len(r['marks'])
                for x,y in points.items():
                    assert 1<=x<=10**300 and y*y==prod(1+a*x for a in r['abc'])
                old = known.setdefault(tuple(r['abc']),{})
                assert all(x in points and points[x]==y for x,y in old.items() if x<=10**300)
                old.update(points)
    else:
        found = {}
        hit_occurrences = 0
        tested = 0
        for r,(u,v,_) in zip(data,pairs,strict=True):
            assert r['pair']==[u,v]
            tested += r.get('rational_halves',r.get('counts',{}).get('rational_abscissas_before_torsion',0))
            for (a,b,c),marks in r['hits']:
                pts=dict(marks)
                assert all(x>0 and y*y==prod(1+k*x for k in (a,b,c)) for x,y in marks)
                seed_pairs=[{x,x*v//u} for x in pts if x%u==0 and x*v//u in pts]
                assert seed_pairs and (c-a-b)%(a*b)==0
                regular=(c-a-b)//(a*b)
                assert all(set(pts)-s=={regular} for s in seed_pairs)
                hit_occurrences+=1
                found.setdefault((a,b,c),{}).update(pts)
                known.setdefault((a,b,c),{}).update(pts)
        out[name]={'rational_abscissas':tested,'distinct_hits':len(found),
                   'hit_occurrences':hit_occurrences,'all_added_marks_equal_regular_input':True}
out['all_known_after_projections'] = {'distinct_models':len(known),
                                      'histogram':dict(Counter(map(len,known.values())))}
out['archive_sha256']={f.name:sha256(f.read_bytes()).hexdigest() for f in sorted(here.glob('*.jsonl.gz'))
                       if not f.name.startswith('control')}
print(json.dumps(out,indent=2,sort_keys=True))
