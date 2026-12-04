"""Rank exact neutral substitutions around the actual acyclic 89 by removed residue components."""
from collections import defaultdict,Counter
from itertools import combinations
from functools import cache
from pathlib import Path
import json
from direct_long import poles
from paired_cap import geometry
from translated_sat import cycle_sets
from three_bridge import pole_table

def run():
    here=Path(__file__).parent;rows=json.loads((here/'C181-odd-arms.json').read_text());old=json.loads((here/'C181-direct-long.incumbent.json').read_text());E=list(map(tuple,old['direct_edges']));cen=old['center'];C,prefix,bulk,O,I,templates=geometry(True,False);prim=templates[cen,1,True]
    sets=[]
    for e in E:
        neighbors={p for p,w in poles(e)};idx=[j for j,(ps,es)in enumerate(sets)if ps&neighbors];grp={e}
        for j in reversed(idx):
            ps,es=sets.pop(j);neighbors|=ps;grp|=es
        sets.append((neighbors,grp))
    groups=[s for _,s in sets];assert all(not pole_table(s)for s in groups);K={e:i for i,es in enumerate(groups)for e in es}
    def pbit(a):return 1<<(a+52)
    candidates=[]
    for row in rows:
        if cen not in row['mandatory_centers']:continue
        es=list(map(tuple,row['edges']));ao=sum(pbit(a)for a,b in es);ai=sum(pbit(b)for a,b in es)
        cl={K[e]for e in E if pbit(e[0])&ao or pbit(e[1])&ai};candidates.append((row['forward'],ao,ai,sum(1<<j for j in cl),es))
    @cache
    def bestclose(mask):
        known=set().union(*(s for j,s in enumerate(groups)if mask>>j&1))
        d=sum(b<0 for a,b in known)-sum(a<0 for a,b in known)
        if d:
            avail=[(j,s)for j,s in enumerate(groups)if not mask>>j&1 and any(min(e)<0 for e in s)]
            oo=[]
            for count in range(1,len(avail)+1):
                for cc in combinations(avail,count):
                    add=set().union(*(s for _,s in cc));dd=sum(b<0 for a,b in add)-sum(a<0 for a,b in add)
                    if d+dd==0:oo.append((len(add)-sum(a<0 for a,b in add),sum(1<<j for j,s in cc)))
            if not oo:return 999,mask
            addmask=min(oo)[1];return bestclose(mask|addmask)
        return len(known)-sum(a<0 for a,b in known),mask
    count=Counter();best=None;bestrows=[];F=[r for r in candidates if r[0]];R=[r for r in candidates if not r[0]]
    for _,ao,ai,mask,es in F:
        for _,bo,bi,mask2,es2 in R:
            if ao&bo or ai&bi:continue
            loss,removed=bestclose(mask|mask2);count[loss]+=1
            if best is not None and loss>best:continue
            kept=set(E)-set().union(*(s for j,s in enumerate(groups)if removed>>j&1));chosen=sorted(kept|set(es+es2));cap=prefix+prim+chosen
            if cycle_sets(bulk+cap):continue
            assert not pole_table(cap)
            score=len(chosen)-sum(a<0 for a,b in chosen);assert score==98-loss
            if best is None or loss<best:best=loss;bestrows=[]
            if len(bestrows)<40:bestrows.append({'loss':loss,'score':score,'direct_edges':chosen,'inserted':es+es2,'dropped_groups':removed})
    result={'original_score':89,'center':cen,'eligible_forward':len(F),'eligible_reverse':len(R),'compatible_low_pair_count':sum(count.values()),'degree_only_counts_by_loss':dict(count),'minimum_acyclic_loss':best,'replacements':bestrows}
    (here/'C181-odd-exchanges.json').write_text(json.dumps(result,separators=(',',':'))+'\n');print({k:v for k,v in result.items()if k not in ('replacements','degree_only_counts_by_loss')});print('best score',bestrows[0]['score']if bestrows else None)
if __name__=='__main__':run()
