"""Enumerate five-edge neutral arms with signed odd low labels through 37."""
import argparse,hashlib,json
from collections import Counter
from itertools import combinations,product
from pathlib import Path
from paired_cap import geometry
from translated_sat import cycle_sets
from three_bridge import pole_table


def generate():
    C,prefix,bulk,O,I,templates=geometry(True,False)
    fixed=prefix+bulk;OO={x for x in O if x>=0};II={x for x in I if x>=0 and x!=143};fo={a for a,b in fixed};fi={b for a,b in fixed}
    primary={u:t for (u,k,f),t in templates.items()if k==1 and f}
    arms={}
    for r in range(1,39,2):
        # All high endpoints lie between 0 and max(OO|II).
        limit=max(OO|II)//2
        half=[v for v in range(-limit,limit+1)if v]
        pairs=[(m,n)for m,n in combinations(half,2)if 2*m*n==r*(m+n)]
        for u in sorted(OO|II):
            for sign in (1,-1):
                if sign==1 and(-r in fi or u not in OO):continue
                if sign==-1 and(-r in fo or u not in II):continue
                for x,y in product(pairs,repeat=2):
                    es=[(u,-r)]+[(u-r-m,u-r+m)for m in x]+[(u+r+n,u+r-n)for n in y]
                    if any(min(e)<0 for e in es[1:]):continue
                    if sign<0:es=[(b,a)for a,b in es]
                    if any((a>=0 and a not in OO)or(b>=0 and b not in II)for a,b in es):continue
                    so={a for a,b in es};si={b for a,b in es}
                    if len(so)!=5 or len(si)!=5 or cycle_sets(fixed+es):continue
                    assert not pole_table(es)
                    valid=[]
                    for v,t in primary.items():
                        if all(a not in so and b not in si for a,b in t)and not cycle_sets(fixed+t+es):valid.append(v)
                    if valid:arms[tuple(sorted(es))]={'radius':r,'center':u,'forward':sign==1,'edges':es,'mandatory_centers':valid}
    return list(arms.values())

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);args=p.parse_args()
    rows=generate();blob=(json.dumps(rows,separators=(',',':'))+'\n').encode();args.output.write_bytes(blob)
    print(len(rows),hashlib.sha256(blob).hexdigest(),sorted(Counter((r['radius'],r['forward'])for r in rows).items()))
