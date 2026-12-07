"""Exact group-translation counts on the five mixed abelian groups of order 32."""
from itertools import combinations
from collections import Counter
import json
from pathlib import Path
from math import prod
here=Path(__file__).resolve().parent
MODS=((16,2),(8,4),(8,2,2),(4,4,2),(4,2,2,2))
class Group:
    def __init__(self,mods):
        self.mods=mods
        self.steps=[prod(mods[:j]) for j in range(len(mods))]
        self.digits=[[(x//t)%m for m,t in zip(mods,self.steps)] for x in range(32)]
        self.table=[[sum(((a+b)%m)*t for a,b,m,t in zip(x,y,mods,self.steps)) for y in self.digits] for x in self.digits]
        self.neg=[self.table[x].index(0) for x in range(32)]
        self.sub=[];self.full=[]
        for t in combinations(range(1,32),3):
            base=(0,*t)
            if min(tuple(sorted(self.table[z][self.neg[x]] for z in base)) for x in base)!=base:continue
            ds=[self.table[y][self.neg[x]] for x in base for y in base if x!=y]
            if set(ds)|{0}==set(base):
                self.sub.append((base,sum(1<<x for x in set(ds))))
            elif len(set(ds))==12:
                self.full.append((base,sum(1<<x for x in ds)))
    def choices(self,k):
        def rec(i,avoid,remain,chosen):
            if not remain:
                yield chosen,avoid;return
            for j in range(i,len(self.sub)-remain+1):
                q,m=self.sub[j]
                if not(m&avoid):yield from rec(j+1,avoid|m,remain-1,(*chosen,j))
        yield from rec(0,0,k,())
    def count(self,enumerate_designs=False):
        profiles={}; eligible={}
        allsets=[] if enumerate_designs else None
        # For a pair of full orbits accumulate the complete prospective incidence mask.
        pair=[(i,j,f|g) for i,(b,f) in enumerate(self.full) for j,(c,g) in enumerate(self.full[i+1:],i+1) if not(f&g)]
        counts=[];subcounts=[];tally={}
        for ns,nf in ((1,2),(5,1),(9,0)):
            ct=nsub=0
            for ids,used in self.choices(ns):
                nsub+=1
                if nf==2:
                    cand=[(i,j) for i,j,u in pair if not(u&used)]
                elif nf==1:
                    cand=[(j,) for j,(q,u) in enumerate(self.full) if not(u&used)]
                else:cand=[()]
                ct+=len(cand)
                if enumerate_designs:allsets.extend((ids,f) for f in cand)
            counts.append(ct); subcounts.append(nsub)
        return {'moduli':list(self.mods),'coordinate_radices':'largest cyclic factor is least-significant digit',
                'subgroup_order4_count':len(self.sub),'eligible_full_orbits':len(self.full),
                'compatible_full_orbit_pairs_before_subgroups':len(pair),'compatible_subgroup_selections_by_1_5_9':subcounts,
                'labelled_translation_designs_by_1_5_9':counts,'total':sum(counts)},allsets
if __name__=='__main__':
    results=[]
    for m in MODS:
        result,_=Group(m).count()
        print(result,flush=True);results.append(result)
    (here/'counts.json').write_text(json.dumps(results,indent=2)+'\n')
