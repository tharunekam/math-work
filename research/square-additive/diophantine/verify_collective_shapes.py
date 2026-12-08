"""Check the 113 new rectangles, the recorded defects, and the complete marked affine-square catalogue."""
import argparse,gzip,json,math
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

def square(t):return t>=0 and math.isqrt(t.numerator)**2==t.numerator and math.isqrt(t.denominator)**2==t.denominator

def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('directory',type=Path);d=ap.parse_args().directory
    def read(n):return json.loads((d/n).read_bytes())
    known=[];groups=defaultdict(list)
    def register(roots,marks):
        cs=[F(z*z) for z in roots]
        assert len(cs)==5 and roots==sorted(set(roots)) and len(marks)==len(set(marks))==4
        assert all(square(t+c) for t in marks for c in cs)
        gap=[int(x-cs[0]) for x in cs];g=math.gcd(*gap);key=tuple(t//g for t in gap)
        assert all(not square(F(v,g)) for v in groups[key]);groups[key].append(g);known.append((cs,marks))
    raw=gzip.decompress((d/'marked-census.jsonl.gz').read_bytes())
    assert sha256(raw).hexdigest()=='e8a5c8281839b2bb9de671bda41cd887534ba63c91e2e905a0c22e1c758f83ce'
    for line in raw.splitlines():
        i,roots,rs,_=json.loads(line);assert len(known)==i;register(roots,list(map(F,rs)))
    for marks,roots,_ in read('higher-generator-seeds.json'):register(roots,[F(x)**2-roots[0]**2 for x in marks])
    baseline=len(known);assert baseline==3656
    coll=read('collective-new-shapes.json')
    pieces=['high-mixed-new','higher-cycle-frontier','collective-extended','collective-conics']
    assert [len(read(n+'.seeds.json')) for n in pieces]==[1,1,94,17]
    assert coll==sum((read(n+'.seeds.json') for n in pieces),[])
    for marks,roots,meta in coll:
        fr=list(map(F,meta['original_five_labels']));fc=list(map(F,meta['original_four_offsets']))
        assert len(set(fr))==5 and len(set(fc))==4 and all(square(x+y) for x in fr for y in fc)
        s=F(*meta['square_scale']);t=F(meta['anchor'])
        assert square(s) and [s*(x+t) for x in fr]==[z*z for z in roots]
        rows=sorted(F(z)**2-roots[0]**2 for z in marks);assert rows==sorted(s*(v-t) for v in fc)
        register(roots,rows)
    junctions=set()
    for n in ['high-new-4096','near-all-merged','high-new-32768','high-mixed-new','higher-cycle-frontier','higher-cycle-62']:
        for z in read(n+'.json')['distinct_junctions']:
            i=z['grid'];cs,rs=known[i];t=F(z['extra']);j=z['missing_column']
            assert t not in rs and [a for a,c in enumerate(cs) if not square(t+c)]==[j] and F(z['missing_sum'])==t+cs[j]
            junctions.add((i,t))
    stats=Counter()
    for base,count,hi in [('high-mixed-direct-million',1,1000000),('collective-direct-100k',95,100000),('collective-conics-direct',17,100000)]:
        v=read(base+'.json');assert v['totals']['charts']==count and v['q_min']==1 and v['q_max']==hi and not v['witnesses'] and v['verified_known_recoveries']==4*count
        for ext,k in [('raw','raw_sha256'),('charts.json','charts_sha256')]:assert sha256((d/(base+'.'+ext)).read_bytes()).hexdigest()==v[k]
        stats.update(v['totals'])
    print(json.dumps(dict(whole_catalogue=len(known),all_cells=20*len(known),fresh=len(coll),fresh_cells=20*len(coll),junctions=len(junctions),direct_totals=stats),sort_keys=True))
if __name__=='__main__':main()
