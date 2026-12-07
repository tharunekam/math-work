"""Exhaust area bipartitions of the paired-oblong N=48 subfamily."""
import argparse,json,subprocess
from collections import Counter
from functools import lru_cache

def allocations(n,target,largest_on_first):
    cumulative=[0]
    for k in range(1,n+1):cumulative.append(cumulative[-1]+k*k)
    def take(k,left,mask):
        if not left:yield mask;return
        if not k or left>cumulative[k]:return
        yield from take(k-1,left,mask)
        if k*k<=left:yield from take(k-1,left-k*k,mask|(1<<(k-1)))
    if largest_on_first:yield from take(n-1,target-n*n,1<<(n-1))
    else:yield from take(n,target,0)

def parity_ok(labels):
    # For each odd k, exactly one coordinate direction alternates imperfectly
    # across its k-by-2k domino, contributing +2k or -2k. Both board totals
    # are zero, hence their sum permits an equal partition of these odd labels.
    odds=[k for k in labels if k%2];total=sum(odds)
    reached=1
    for k in odds:reached|=reached<<k
    return total%2==0 and bool(reached>>(total//2)&1)

def expand(side,dominoes):
    original=[]
    for k,x,y,w,h in dominoes:
        x*=2;y*=2
        if (w,h)==(k,2*k):
            original.extend([(2*k-1,x,y,2*k,2*k-1),(2*k,x,y+2*k-1,2*k,2*k+1)])
        elif (w,h)==(2*k,k):
            original.extend([(2*k-1,x,y,2*k-1,2*k),(2*k,x+2*k-1,y,2*k+1,2*k)])
        else:raise ValueError('Invalid macro geometry')
    return 2*side,original

def validate(s,boxes):
    assert sum(w*h for k,x,y,w,h in boxes)==s*s
    assert len(set(b[0] for b in boxes))==len(boxes)
    for i,(k,x,y,w,h) in enumerate(boxes):
        assert sorted((w,h))==[k,k+1] and min(x,y)>=0 and x+w<=s and y+h<=s
        for _,X,Y,W,H in boxes[:i]:
            assert x+w<=X or X+W<=x or y+h<=Y or Y+H<=y

def main():
    p=argparse.ArgumentParser();p.add_argument('solver');p.add_argument('--index',type=int,required=True)
    p.add_argument('--shards',type=int,default=4);p.add_argument('--budget',type=int,default=70000);a=p.parse_args()
    full=(1<<24)-1;stats=Counter();survivors=[]
    @lru_cache(6000)
    def solve(s,mask,budget):
        labs=[k for k in range(1,25) if mask>>(k-1)&1]
        if not labs or 2*max(labs)>s:return 'EXHAUSTED',0,[]
        if not parity_ok(labs):return 'PARITY',0,[]
        out=subprocess.check_output([a.solver,'--domino',str(s),str(budget),*map(str,labs)],text=True).splitlines()
        status,nodes=out[0].split()
        placements=[tuple(map(int,l.split())) for l in out[1:]]
        if placements:
            assert sorted(q[0] for q in placements)==labs
            validate(*expand(s,placements))
        return status,int(nodes),placements
    # This positive, ten-domino case is obtained by independent guillotine DP.
    st,_,_=solve(48,599227,1000000)
    assert st=='WITNESS',st
    total=2*sum(k*k for k in range(1,25))
    from math import isqrt
    pairs=[]
    for s in range(2,isqrt(total//2)+1,2):
        t=isqrt(total-s*s)
        if t%2==0 and s*s+t*t==total:pairs.append((s,t))
    assert pairs==[(14,98),(70,70)]
    assert sum(1 for _ in allocations(24,70*70//2,True))==5419
    for s,t in pairs:
        for idx,m in enumerate(allocations(24,s*s//2,s==t)):
            if idx%a.shards!=a.index:continue
            stats['bipartitions']+=1
            pair=sorted([(s,m),(t,full^m)],key=lambda q:q[1].bit_count())
            answers=[]
            for side,mask in pair:
                name,nodes,g=solve(side,mask,a.budget)
                stats['nodes']+=nodes;stats[name]+=1
                answers.append([name,g])
                if name in ('EXHAUSTED','PARITY'):break
            if any(x in ('EXHAUSTED','PARITY') for x,_ in answers):continue
            if any(x=='WITNESS' for x,_ in answers):
                for j,(status,g) in enumerate(answers):
                    if status=='UNKNOWN':
                        status,nodes,g=solve(*pair[j],min(100*a.budget,5000000))
                        stats['nodes']+=nodes;stats['deep_'+status]+=1;answers[j]=[status,g]
            if any(x in ('EXHAUSTED','PARITY') for x,_ in answers):continue
            if all(x=='WITNESS' for x,_ in answers):
                boards=[expand(q[0],out[1]) for q,out in zip(pair,answers)]
                for side,g in boards:validate(side,g)
                assert sorted(b[0] for _,g in boards for b in g)==list(range(1,49))
                print(json.dumps({'n':48,'squares':boards}),flush=True);return
            survivors.append([s,t,str(m),[x for x,_ in answers]])
    print(json.dumps({'shard':a.index,'stats':stats,'remaining':survivors}),flush=True)

if __name__=='__main__':main()
