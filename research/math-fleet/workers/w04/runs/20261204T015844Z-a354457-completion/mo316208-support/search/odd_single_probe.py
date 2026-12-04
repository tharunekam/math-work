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
    def bestclose(mask,desired=0):
        known=set().union(*(s for j,s in enumerate(groups)if mask>>j&1))
        d=sum(b<0 for a,b in known)-sum(a<0 for a,b in known)
        if d!=desired:
            avail=[(j,s)for j,s in enumerate(groups)if not mask>>j&1 and any(min(e)<0 for e in s)]
            oo=[]
            for count in range(1,len(avail)+1):
                for cc in combinations(avail,count):
                    add=set().union(*(s for _,s in cc));dd=sum(b<0 for a,b in add)-sum(a<0 for a,b in add)
                    if d+dd==desired:oo.append((len(add)-sum(a<0 for a,b in add),sum(1<<j for j,s in cc)))
            if not oo:return 999,mask
            addmask=min(oo)[1];return bestclose(mask|addmask,desired)
        return len(known)-sum(a<0 for a,b in known),mask
    best=[];bestscore=0;ct=0
    even=[(f,es)for (u,k,f),es in templates.items()if not(f and k==1)and all(a not in {c for c,d in prim} and b not in {d for c,d in prim}for a,b in es)]
    for f,ao,ai,mask,es in candidates:
        for z in [(None,[])]+[(f2,t)for f2,t in even if f2!=f]:
            es2=z[1];bo=sum(pbit(a)for a,b in es2);bi=sum(pbit(b)for a,b in es2)
            if ao&bo or ai&bi:continue
            mask2=sum(1<<j for j in {K[e]for e in E if pbit(e[0])&bo or pbit(e[1])&bi})
            desired=(1 if f else -1)if not es2 else 0
            loss,removed=bestclose(mask|mask2,desired)
            score=89+sum(a>=0 for a,b in es+list(es2))-loss;ct+=1
            if score<bestscore:continue
            oldkeep=set(E)-set().union(*(ss for j,ss in enumerate(groups)if removed>>j&1))
            chosen=sorted(oldkeep|set(es+list(es2)));cap=prefix+prim+chosen
            if cycle_sets(bulk+cap):continue
            assert not pole_table(cap) and sum(a<0 for a,b in chosen)==sum(b<0 for a,b in chosen)
            assert score==len(chosen)-sum(a<0 for a,b in chosen)
            if score>bestscore:best=[];bestscore=score
            if len(best)<40:best.append({'score':score,'center':cen,'direct_edges':chosen,'inserted':es+list(es2)})
    (here/'C181-odd-single-replacements.json').write_text(json.dumps({'score':bestscore,'tested':ct,'witnesses':best},separators=(',',':'))+'\n');print('best',bestscore,'witnesses',len(best),'tested',ct)
if __name__=='__main__':run()
