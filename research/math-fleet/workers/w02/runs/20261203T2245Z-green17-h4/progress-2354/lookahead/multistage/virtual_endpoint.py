"""Use virtual red cell 278 in a proven AP obstruction. Every learned clause is replayed on original IDs."""
from pathlib import Path
from collections import Counter
import json,hashlib
p=Path(__file__).resolve().parent
green=p.parent.parent
base=[tuple(map(int,r.split()[:-1])) for r in (green/'certificate/h4.cnf').read_text().splitlines()[1:]]
index={frozenset(c):i for i,c in enumerate(base,1)}
templates=[]
for t in json.loads((green/'strategy/motif-templates.json').read_text()):
    templates.append((t['R'],[(-1,e) for e in t['reasons']]+[(1,[t['start']+t['step']*i for i in range(17)])]))
for t in json.loads((p/'checked-primary/schemas.json').read_text()):
    templates.append((t['red'],t['reasons']))
pool={}
for red,why in templates:
    support={*red,*(x for _,e in why for x in e)}
    for orient in (1,-1):
        lo=min(orient*x for x in support);hi=max(orient*x for x in support)
        if hi not in {orient*x for x in red}:continue
        for h in range(1,278//(hi-lo)+1):
            def z(x):return 278+(orient*x-hi)*h
            rg={z(v) for v in red}
            assert 278 in rg
            rg.remove(278)
            target=tuple(sorted(-1-x for x in rg))
            if target in pool:continue
            # Drop target assumptions already impossible from the suffix/negative pairs or triples.
            if any(frozenset(c)<=set(target) for c in [(-277,),(-278,)]):continue
            if any(frozenset((a,b)) in index for a in target for b in target if a<b):continue
            if any(frozenset((a,b,d)) in index for a in target for b in target for d in target if a<b<d):continue
            hints=[];vals={v+1 for v in rg}
            for k,(sign,e) in enumerate(why):
                transformed=[z(v) for v in e]
                if 278 in transformed:assert sign==-1
                c=frozenset(sign*(q+1) for q in transformed if q!=278)
                cid=index[c];hints.append(cid)
                assert not c&vals
                unset=[l for l in c if -l not in vals]
                if k+1==len(why):assert not unset
                else:assert len(unset)==1;vals.add(unset[0])
            pool[target]=hints
out=p/'checked-endpoint';out.mkdir(exist_ok=True)
with (out/'additions.lrat').open('w') as f:
    for i,(c,hints) in enumerate(sorted(pool.items()),21603):
        f.write(f'{i} '+' '.join(map(str,c))+' 0 '+' '.join(map(str,hints))+' 0\n')
ms=Counter(map(len,pool))
summary={'new_boundary_clause_widths':ms,'total_original_hints':sum(map(len,pool.values())),
         'width5':[list(c) for c in pool if len(c)==5],'all_original_replay_checked':True}
(out/'report.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary))
