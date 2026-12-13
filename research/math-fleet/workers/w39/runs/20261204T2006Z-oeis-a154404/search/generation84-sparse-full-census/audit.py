# Third, exact trial-division census of all minimizers among the zero-prefix targets.
from math import comb,isqrt
from pathlib import Path
from hashlib import sha256
import json
rows=[]; shards=[]; prev=50020498612224
for i in range(17):
    p=Path(f'shard-{i}.primary'); q=Path(f'shard-{i}.independent')
    assert p.read_bytes()==q.read_bytes() and Path(f'shard-{i}.receipt').read_text().startswith(f'shard {i} exit 0 0\n')
    ls=p.read_text().splitlines(); m=ls[-1].split(); assert m[0]=='summary'
    lo,hi,n,h,sh,pref,base,candidates,tests,zero,minimum,occ,indexed=map(int,m[1:])
    assert lo==prev+1 and hi-lo+1==n and not zero and len(ls)-1==candidates and sh==1706 and pref==596 and h==2**26
    prev=hi; rr=[list(map(int,x.split()[1:])) for x in ls[:-1]]
    assert all(lo<=r[0]<=hi and r[1]==len(r[3:])==len(set(r[3:])) and r[2]>=r[1]>0 for r in rr)
    assert min(r[1] for r in rr)==minimum and sum(r[1] for r in rr)==occ and sum(r[2] for r in rr)==indexed
    rows+=rr; shards.append([i,lo,hi,n,h,base,candidates,tests,minimum,occ,indexed,sha256(p.read_bytes()).hexdigest()])
assert len({r[0] for r in rows})==len(rows)
mins=[r for r in rows if r[1]==min(x[1] for x in rows)]
R=isqrt(max(r[0] for r in mins)); a=bytearray(b'\x01')*(R+1); a[:2]=b'\x00\x00'
for q in range(2,isqrt(R)+1):
    if a[q]: a[q*q:R+1:q]=b'\x00'*((R-q*q)//q+1)
ps=[i for i in range(2,R+1) if a[i]]
D=0; total_pairs=0; audit=[]
for n,count,ix,*witnesses in mins:
    fs=[];u,v=1,2;s=2
    while u<=n-4: fs.append((s,u));u,v=v,u+v;s+=1
    cs=[];t=1
    while True:
        c=comb(2*t,t)//(t+1)
        if c>n-4: break
        cs.append((t,c));t+=1
    pairs=0; good=[]; pmap={}
    for s,f in fs:
        for t,c in cs:
            p=n-f-c
            if p<3: continue
            pairs+=1
            if not p&1: continue
            if p not in pmap:
                fac=0
                for q in ps:
                    if q*q>p: break
                    D+=1
                    if p%q==0: fac=q;break
                pmap[p]=fac==0
            if pmap[p]:
                assert s>=2 and s<=n+1 and 1<=t<=n and f+c>2**26
                good.append((s,t,p))
    assert len(good)==ix and len(set(p for s,t,p in good))==count and set(witnesses)==set(p for s,t,p in good)
    total_pairs+=pairs; audit.append({'n':n,'eligible_pairs':pairs,'distinct':count,'indexed':ix,'witnesses':good})
print(json.dumps({'lower':shards[0][1],'upper':shards[-1][2],'count':sum(r[3] for r in shards),'prefix_zero_targets':len(rows),'fallback_tests_per_algorithm':sum(r[7] for r in shards),'prime_occurrences':sum(r[1] for r in rows),'indexed_occurrences':sum(r[2] for r in rows),'minimum_selected':mins[0][1],'independent_trial_divisions':D,'independent_pairs':total_pairs,'minimizer_audits':audit,'shards':shards},indent=2))
Path('candidate-counts.csv').write_text('n,distinct,indexed\n'+''.join(f'{r[0]},{r[1]},{r[2]}\n' for r in rows))
