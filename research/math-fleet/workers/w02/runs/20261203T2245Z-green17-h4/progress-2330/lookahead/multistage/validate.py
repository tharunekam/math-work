"""Extract and independently replay affine RUP consequences against the original AP clauses."""
from itertools import combinations
from pathlib import Path
from collections import Counter
import json,sys,hashlib
root=Path(__file__).resolve().parent
core=root.parent.parent/'certificate/h4.cnf'
rows=core.read_text().splitlines()
base=[tuple(map(int,l.split()[:-1])) for l in rows[1:]]
idx={frozenset(c):i for i,c in enumerate(base,1)}
def witness(seed,actions):
    R=set(seed);B=set();reasons=[]
    def block(z):
        if z in B:return False
        pair=next(((p,q) for p,q in combinations(sorted(R),2) if z in (2*p-q,2*q-p) or 2*z==p+q),None)
        assert pair,(R,z)
        reasons.append((-1,tuple(sorted((z,)+pair))))
        if z in R:return True
        B.add(z);return False
    for a,d,forced in actions:
        ap=tuple(a+j*d for j in range(17)); goal=None if forced==-10000 else forced
        if goal is not None and goal in R:continue
        for z in ap:
            if z!=goal and block(z):return reasons
        reasons.append((1,ap))
        if goal is None or goal in B:return reasons
        R.add(goal)
        for p,q in combinations(sorted(R),2):
            if 2*q-p in R:
                reasons.append((-1,(p,q,2*q-p)));return reasons
    raise ValueError(('no final conflict',seed,actions))
def convert(seed,actions):
    why=witness(seed,actions)
    lo=min(min(seed),min(z for _,e in why for z in e))
    hi=max(max(seed),max(z for _,e in why for z in e))
    return dict(red=seed,reasons=why,lo=lo,hi=hi)
spec={}
for line in (root/sys.argv[1]).read_text().splitlines():
    a,b=line.split('|');a=a.split()
    seed=tuple(map(int,a[1:]))
    tokens=b.split();tokens=tokens[:tokens.index('conflict-red')] if 'conflict-red' in tokens else tokens
    why=[tuple(map(int,t.split(','))) for t in tokens]
    t=convert(seed,why)
    spec[(seed,tuple(why))]=t
new={}
for t in spec.values():
    seed=t['red'];why=t['reasons'];lo=t['lo'];hi=t['hi']
    for s in (1,-1):
        left,right=sorted((s*lo,s*hi))
        for h in range(1,277//(hi-lo)+1):
            for b in range(1-h*left,279-h*right):
                def pos(z):return b+s*h*z
                rg=sorted(pos(x) for x in seed);target=tuple(-v for v in rg)
                if target in new:continue
                ids=[idx[frozenset(sign*pos(v) for v in e)] for sign,e in why]
                assert max(ids)<=21460 # only original prefix AP families
                vals=set(rg)
                for j,i in enumerate(ids):
                    c=base[i-1]
                    assert not (set(c)&vals)
                    openl=[l for l in c if -l not in vals]
                    if j+1==len(ids):assert not openl
                    else: assert len(openl)==1;vals.add(openl[0])
                new[target]=ids
out=root/sys.argv[2];out.mkdir(exist_ok=True)
prior_source=root.parent.parent/'strategy/motif6.cnf'
old={frozenset(map(int,l.split()[:-1])) for l in prior_source.read_text().splitlines()[21603:]}
with (out/'schemas.json').open('w') as f: json.dump(list(spec.values()),f,separators=(',',':'))
lines=[];lrat=[]
for i,(c,hnts) in enumerate(sorted(new.items()),21603):
    lines.append(' '.join(map(str,c))+' 0\n')
    lrat.append(f'{i} '+lines[-1].strip()+' '+' '.join(map(str,hnts))+' 0\n')
cnf=f'p cnf 278 {21602+len(lines)}\n'+'\n'.join(rows[1:])+'\n'+''.join(lines)
(out/'strengthened.cnf').write_text(cnf);(out/'additions.lrat').write_text(''.join(lrat))
res={'source':sys.argv[1],'templates':len(spec),'accepted_widths':dict(Counter(map(len,new))),
     'overlap_prior':sum(frozenset(c) in old for c in new),'total_hints':sum(map(len,new.values())),
     'direct_or_multistage_template_hints':dict(Counter(len(t['reasons']) for t in spec.values())),
     'cnf_sha256':hashlib.sha256(cnf.encode()).hexdigest(),'status':'all mapped original-only RUP checked'}
(out/'report.json').write_text(json.dumps(res,indent=2)+'\n');print(json.dumps(res))
