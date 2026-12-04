"""Construct neutral 5–7 arc tiles at the four scarcest translated cap ports."""

import json
from collections import Counter,defaultdict
from itertools import combinations
from math import gcd,lcm
from pathlib import Path


def generate(outs,ins):
    groups=defaultdict(list)
    for a in outs:
        for b in ins:
            if a!=b:
                groups[a+b].append((a,b))
    special=lambda e:e[0] in (131,160) or e[1] in (143,156)
    seen=set()
    for arcs in groups.values():
        if not any(map(special,arcs)):
            continue
        scale=lcm(*(abs(b-a) for a,b in arcs))
        w={e:scale//(e[1]-e[0]) for e in arcs}
        while w:
            bad=set()
            for e,weight in w.items():
                g=gcd(*(abs(v) for f,v in w.items() if f!=e and f!=e[::-1]))
                if not g or weight%g:
                    bad.add(e)
            if not bad:break
            w={e:x for e,x in w.items() if e not in bad}
        if not any(map(special,w)):
            continue
        denominator_bits={d:1<<i for i,d in enumerate(sorted({abs(b-a) for a,b in w}))}
        for e in filter(special,w):
            others=[f for f in w if f!=e and f!=e[::-1]]
            by_size={}
            for k in (2,3):
                table=defaultdict(list)
                for c in combinations(others,k):
                    mask=0
                    for a,b in c:mask|=denominator_bits[abs(b-a)]
                    if mask.bit_count()==k:
                        table[sum(w[f] for f in c)].append((mask,c))
                by_size[k]=table
            for i,j in ((2,2),(2,3),(3,3)):
                for v,left in by_size[i].items():
                    right=by_size[j].get(-w[e]-v,())
                    for m,a in left:
                        for n,b in right:
                            if m&n:continue
                            tile=tuple(sorted((e,)+a+b))
                            if len(tile)==6 and any(sum(w[f] for f in t)==0 for t in combinations(tile,3)):
                                continue
                            if len(tile)==7 and any(sum(w[f] for f in t)==0 for t in combinations(tile,3)):
                                continue
                            if tile not in seen:
                                seen.add(tile)
                                yield tile


if __name__=='__main__':
    folder=Path(__file__).resolve().parent
    r=json.loads((folder/'C181-field-cover.json').read_text())
    tiles=sorted(generate(r['out'],r['in']))
    output=folder/'C181-rare-tiles.json'
    output.write_text(json.dumps(tiles,separators=(',',':'))+'\n')
    for typ,slot in [(0,160),(1,156),(1,143),(0,131)]:
        matched=[t for t in tiles if any(e[typ]==slot for e in t)]
        print(typ,slot,dict(sorted(Counter(len(t) for t in matched).items())),
              'distinct directed arcs',len({e for t in matched for e in t if e[typ]==slot}))
