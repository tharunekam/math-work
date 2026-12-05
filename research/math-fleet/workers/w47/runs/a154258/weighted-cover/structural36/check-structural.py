"""Compare the bounded-search algorithm with direct independent subset enumeration."""
from collections import Counter
from pathlib import Path
from itertools import product
from math import gcd,lcm
import hashlib,json,random,subprocess,sys

d=Path(__file__).resolve().parent; table=json.loads((d/'data/periods-and-filters.json').read_text())
period={int(p):r for p,r in table['periods'].items() if not r['excluded']}
caps={int(q):v for q,v in table['qcap'].items()}
binary=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]); prof=(d/'data/period-profiles.txt').resolve()
def eligible(ps):
    allq={int(q) for p in ps for q in period[p]['factors']}
    fs={q:[period[p]['factors'].get(str(q),0) for p in ps] for q in allq}
    cost=sum(max(v)*(1 if q==2 else (q-1)//2) for q,v in fs.items())
    if cost>36 or any(sum(p<t for p in ps)>36-b for t,b in ((157,3),(503,2),(2309,1))):return False
    for q,ex in fs.items():
        if q<5:continue
        e=max(ex)
        need=caps[q][min(e,len(caps[q]))-1] if q in caps else ((q*q + (4*q+8)//3 - 1)//((4*q+8)//3) if q>=7 else (q+1)//2)
        if sum(v<e for v in ex)>36-need:return False
    return True

def brute(n,rows,fix):
    options=[]
    for p,groups in rows.items():
        f=fix.get(p,-2)
        options.append([-1,*range(len(groups))] if f==-2 else [f])
    dedup={}
    for choice in product(*options):
        used=[p for p,c in zip(rows,choice) if c>=0]
        cov=set()
        for (p,g),c in zip(rows.items(),choice):
            if c>=0:cov.update(g[c])
        if len(cov)+4*(36-len(used))<n:continue
        key=tuple(used)
        if key not in dedup:dedup[key]=eligible(used)
        if dedup[key]:return True
    return False

rng=random.Random(36071923);base=list(period)
tests=[]
for z in range(135):
    n=rng.randint(145,181)
    ps=[3,5,7,*rng.sample([p for p in base if p not in (3,5,7)],4)]
    rows={}
    for p in ps:
        remaining=list(range(n));rng.shuffle(remaining)
        groups=[]
        for _ in range(rng.randint(1,2)):
            m=rng.randint(5,13);groups.append(remaining[:m]);remaining=remaining[m:]
        rows[p]=sorted(groups,key=len,reverse=True)
    fix={p:rng.choice([-2,-1,0]) for p in [3,5,7]}
    raw=[f'{n} 4 {len(rows)}']
    for p,g in rows.items():
        raw.append(f'{p} {len(g)}')
        raw.extend(' '.join(map(str,[len(ix),*ix])) for ix in g)
    ans=brute(n,rows,fix)
    o=subprocess.check_output([str(binary),'36',str(fix[3]),str(fix[5]),str(prof),str(fix[7])],input=('\n'.join(raw)+'\n').encode()).decode().split()
    assert bool(int(o[3]))==ans,(z,ans,o)
    tests.append(ans)
assert any(tests) and not all(tests)
r={'synthetic_cases':len(tests),'feasible':sum(tests),'infeasible':len(tests)-sum(tests),'seed':36071923,'all_equal':True,
   'solver_sha256':hashlib.sha256((d/'structural-count.cpp').read_bytes()).hexdigest(),'reference':'Direct Cartesian enumeration of each prime omission or class, followed by an independent joint-period cost, rank, single-prime incidence and top-layer incidence tests.'}
out.write_text(json.dumps(r,indent=2)+'\n');print(r)
