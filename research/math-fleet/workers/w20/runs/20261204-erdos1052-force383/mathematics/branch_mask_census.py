"""Measure common odd divisors across branch intervals in the two certified plans."""
from pathlib import Path
from collections import Counter,defaultdict
from math import prod
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'certificate'))
from generate_linear_plan import LinearTree,ROOTS
from singleton_half_search import ratio
from generate_subtrees import divisors,composite
vis=Counter();rows=Counter();excluded=Counter();powers=defaultdict(set)
for lab in ROOTS:
    tree=LinearTree(lab)
    for i,st in tree.states.items():
        if tree.code[i]<2:continue
        tokens,v,N=st;num,den=ratio(st);C=2*len(tokens)+4;U=C*den//(num-den)+C
        for d in dict.fromkeys(divisors(tokens)):
            low=max(1,(N//d).bit_length())
            high=min(60,((U+1)//d).bit_length()-1)
            for a in range(low,high+1):
                r=d*(1<<a)-1
                assert N<=r<=U
                vis[d]+=1;excluded[d]+=bool(composite(r));powers[d].add(a)
            if low<=high:rows[d]+=1
top=vis.most_common()
doc={'status':'measurement only','total_candidates':sum(vis.values()),'distinct_divisors':len(vis),'distinct_candidates':sum(map(len,powers.values())),'ranked_reusable_divisors':[{'top':k,'candidate_visits':sum(c for _,c in top[:k]),'composite_visits_skippable':sum(excluded[d] for d,_ in top[:k]),'distinct_observed_powers':sum(len(powers[d]) for d,_ in top[:k]),'divisor_rows':sum(rows[d] for d,_ in top[:k])} for k in [1,5,10,25,50,100,200,500,1000]],'rank_top':top[:30]}
(HERE/'branch-mask-census.json').write_text(json.dumps(doc,indent=2)+'\n');print(json.dumps({k:v for k,v in doc.items() if k!='rank_top'}))
