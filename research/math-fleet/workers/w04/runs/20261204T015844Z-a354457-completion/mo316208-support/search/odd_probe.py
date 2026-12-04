"""Read-only exact probe of which odd-radius neutral arms can meet frozen geometry and known holes."""
from collections import Counter,defaultdict
from itertools import combinations,product
from pathlib import Path
from paired_cap import geometry
from direct_long import poles
from translated_sat import cycle_sets
from three_bridge import pole_table
from fractions import Fraction
import json
C,prefix,bulk,O,I,templates=geometry(True,False)
fixed=prefix+bulk
O={x for x in O if x>=0};I={x for x in I if x>=0 and x!=143}
old=json.loads((Path(__file__).parent/'C181-direct-long.incumbent.json').read_text())
occ=templates[9,1,True]+list(map(tuple,old['direct_edges']));oldO={a for a,b in occ};oldI={b for a,b in occ}
occupied_o={a for a,b in fixed};occupied_i={b for a,b in fixed};allrows=[];minconf=Counter();instance={}
for r in range(1,39,2):
    half=[v for v in range(-80,81)if v]
    pairs=[(m,n)for m,n in combinations(half,2) if 2*m*n==r*(m+n)]
    for u in O|I:
        for sign in (1,-1):
            if sign==1 and (-r in occupied_i or u not in O):continue
            if sign==-1 and (-r in occupied_o or u not in I):continue
            for x,y in product(pairs,repeat=2):
                edges=[(u,-r)]+[(u-r-m,u-r+m)for m in x]+[(u+r+n,u+r-n)for n in y]
                if any(min(e)<0 for e in edges[1:]):continue
                if sign<0:edges=[(b,a)for a,b in edges]
                if not all((a<0 or a in O)and(b<0 or b in I)for a,b in edges):continue
                if len(set(a for a,b in edges))!=5 or len(set(b for a,b in edges))!=5:continue
                if cycle_sets(fixed+edges):continue
                assert not pole_table(edges)
                conf={e for e in occ if any(e[0]==a or e[1]==b for a,b in edges)}
                key=(r,sign)
                if key not in instance or len(conf)<len(instance[key][1]):instance[key]=(edges,sorted(conf))
                allrows.append((r,sign,u,edges));minconf[key]+=1
print('ROW COUNTS',sorted(minconf.items()));print('MIN CONFLICT',sorted((len(c),r,s,e,c)for (r,s),(e,c)in instance.items())[:4]);print('total',len(allrows))
