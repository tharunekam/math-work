"""Search adjacent-pair-local edge maxima, maximizing variance on tied moves.

The lexicographic objective (total edge count, total squared degree) increases
strictly, so this finite search cannot cycle. This generator is not a proof.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json,random,time
from star_local_counterexample import run

ROOT=Path(__file__).resolve().parent

def best_independent(conflict,weights,L,retained):
    best=(-1,-1,0)
    def rec(left,take,a,b,w):
        nonlocal best
        if a+b+retained+left.bit_count()<best[0]:return
        if not left:
            value=(a+b+retained,w+(a+retained)**2+(b+retained)**2,take)
            if value[:2]>best[:2]:best=value
            return
        bit=left&-left;i=bit.bit_length()-1;rest=left^bit
        rec(rest&~conflict[i],take|bit,a+(i<L),b+(i>=L),w+weights[i])
        rec(rest,take,a,b,w)
    rec((1<<(2*L))-1,0,0,0,0)
    return best

def improve(n,stars,seed):
    rng=random.Random(seed);N=1<<n
    cube_edges=[(x,i) for x in range(N) for i in range(n) if not x&(1<<i)]
    def set_edge(x,i,on):
        bit=1<<i;y=x^bit
        if on:stars[x]|=bit;stars[y]|=bit
        else:stars[x]&=~bit;stars[y]&=~bit
    steps=0;sweeps=0
    while True:
        changed=False;rng.shuffle(cube_edges)
        for x,i in cube_edges:
            y=x^(1<<i);dirs=[j for j in range(n) if j!=i]
            variables=[(x,j) for j in dirs]+[(y,j) for j in dirs]
            L=n-1;conflict=[0]*(2*L)
            old=0
            for a,(v,j) in enumerate(variables):
                if(stars[v]>>j)&1:old|=1<<a
            for side,v in enumerate([x,y]):
                for a,b in combinations(range(L),2):
                    j,k=dirs[a],dirs[b]
                    if(stars[v^(1<<j)]>>k)&1 and(stars[v^(1<<k)]>>j)&1:
                        aa=side*L+a;bb=side*L+b
                        conflict[aa]|=1<<bb;conflict[bb]|=1<<aa
            weights=[2*(stars[v^(1<<j)].bit_count()-((old>>a)&1))+1
                     for a,(v,j) in enumerate(variables)]
            oldbit=(stars[x]>>i)&1
            current=(old.bit_count()+oldbit,
                     stars[x].bit_count()**2+stars[y].bit_count()**2+
                     sum(weights[a] for a in range(2*L) if(old>>a)&1))
            best=current+(None,None)
            for retained in [0,1]:
                c=conflict.copy()
                if retained:
                    for a,j in enumerate(dirs):
                        if(stars[x^(1<<j)]>>i)&1:
                            c[a]|=1<<(a+L);c[a+L]|=1<<a
                opt=best_independent(c,weights,L,retained)
                if opt[:2]>best[:2]:best=opt[:2]+(opt[2],retained)
            if best[2] is not None:
                for a,(v,j) in enumerate(variables):
                    set_edge(v,j,bool((best[2]>>a)&1))
                set_edge(x,i,bool(best[3]))
                changed=True;steps+=1
        sweeps+=1
        if not changed:break
    deg=[s.bit_count() for s in stars];m=sum(deg)//2
    C=n*(n-1)//2*(1<<(n-2));D=(sum(d*d for d in deg)-2*n*m+2*C)//2
    for x in range(N):
        for i,j in combinations(range(n),2):
            assert not((stars[x]>>i)&1 and(stars[x]>>j)&1 and
                       (stars[x^(1<<i)]>>j)&1 and(stars[x^(1<<j)]>>i)&1)
    return {'n':n,'edges':m,'D':D,'steps':steps,'sweeps':sweeps,
            'degrees':dict(Counter(deg))},stars

if __name__=='__main__':
    start=time.monotonic();records=[]
    for n,seeds in [(6,500),(7,50),(8,10)]:
        for seed in range(seeds):
            rec,stars=run(n,seed)
            result,stars=improve(n,stars,seed)
            result['seed']=seed;records.append(result)
            if result['D']>0 and result['edges']>n*(1<<n)//4:
                out={'summary':result,'edges':[[x,x^(1<<i)]for x,s in enumerate(stars)
                     for i in range(n) if not x&(1<<i) and(s>>i)&1]}
                (ROOT/'pair-variance-positive-D.json').write_text(json.dumps(out,indent=2)+'\n')
                print('FOUND',result,flush=True)
                break
            if seed%50==49:print('completed',n,seed+1,'maxD',max(r['D']for r in records if r['n']==n),flush=True)
        else:continue
        break
    (ROOT/'pair-variance-search-receipt.json').write_text(json.dumps({'seconds':time.monotonic()-start,'records':records},indent=2)+'\n')
    print('seconds',time.monotonic()-start,flush=True)
