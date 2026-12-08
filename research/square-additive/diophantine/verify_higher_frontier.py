"""Check the published charts, 24-cell junctions and finite denominator-search receipts independently."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
import gzip
import hashlib
import json
import math
from pathlib import Path

def square(x):
    return x >= 0 and math.isqrt(x.numerator)**2 == x.numerator and math.isqrt(x.denominator)**2 == x.denominator

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory', type=Path)
    location=ap.parse_args().directory
    def read(name): return json.loads((location/name).read_bytes())
    master=gzip.decompress((location/'marked-census.jsonl.gz').read_bytes())
    assert hashlib.sha256(master).hexdigest()=='e8a5c8281839b2bb9de671bda41cd887534ba63c91e2e905a0c22e1c758f83ce'
    groups=defaultdict(list)
    known=[]
    def append(roots,rows):
        columns=[F(u*u) for u in roots]
        assert len(rows)==len(set(rows))==4 and roots==sorted(set(roots)) and len(roots)==5
        assert all(square(t+c) for t in rows for c in columns)
        ds=[int(c-columns[0]) for c in columns]
        scale=math.gcd(*ds); key=tuple(i//scale for i in ds)
        assert all(not square(F(scale,old)) for old in groups[key])
        groups[key].append(scale)
        known.append((columns,rows))
    for line in master.splitlines():
        gid,roots,rows,_=json.loads(line)
        assert gid==len(known)
        append(roots,list(map(F,rows)))
    junctions=set()
    for name in ['high-new-4096','near-all-merged','high-new-32768']:
        for z in read(name+'.json')['distinct_junctions']:
            t=F(z['extra']);columns,rows=known[z['grid']]
            assert t not in rows
            miss=[i for i,c in enumerate(columns) if not square(t+c)]
            assert miss==[z['missing_column']] and F(z['missing_sum'])==t+columns[miss[0]]
            assert sum(square(y+c) for y in [*rows,t] for c in columns)==24
            junctions.add((z['grid'],t))
    sets=read('higher-generator-seeds.json')
    assert len(sets)==60
    for marks,roots,provenance in sets:
        old_c,old_r=known[provenance['grid']]
        labels=list(map(F,provenance['original_five_labels']))
        shifts=list(map(F,provenance['original_four_offsets']))
        assert len(set(labels))==5 and len(set(shifts))==4
        assert all(square(a+b) for a in labels for b in shifts)
        assert shifts==[old_c[j] for j in provenance['matching_columns']]
        new=set(labels)-set(old_r)
        assert new==set(map(F,provenance.get('used_additional_offsets',[provenance.get('additional_offset','0')])))
        assert all((provenance['grid'],v) in junctions for v in new)
        u,v=provenance['square_scale']
        scale=F(u,v);anchor=F(provenance['anchor'])
        assert square(scale) and [scale*(a+anchor) for a in labels]==[r*r for r in roots]
        rows=[F(m)**2-roots[0]**2 for m in marks]
        assert sorted(rows)==sorted(scale*(t-anchor) for t in shifts)
        append(roots,rows)
    totals=defaultdict(int)
    for n,size in [('high-new',40),('high-pool',11),('near-all',4),('high-shell',5)]:
        base=n+'-direct-100k'
        d=read(base+'.json'); charts=read(base+'.charts.json')
        assert d['q_min']==1 and d['q_max']==100000 and not d['witnesses']
        assert d['totals']['charts']==size and d['verified_known_recoveries']==4*size
        for ext,field in [('raw','raw_sha256'),('charts.json','charts_sha256')]:
            assert hashlib.sha256((location/(base+'.'+ext)).read_bytes()).hexdigest()==d[field]
        for delta,extra,rows in charts:
            assert len(set(rows))==4 and all(square(F(t)+c) for t in rows for c in [0,delta,*map(F,extra)])
        for k,v in d['totals'].items():totals[k]+=v
    print(json.dumps(dict(marked_charts=len(known),total_cells=20*len(known),new_charts=len(sets),unique_junctions=len(junctions),
        direct_totals=totals),sort_keys=True))
if __name__=='__main__':main()
