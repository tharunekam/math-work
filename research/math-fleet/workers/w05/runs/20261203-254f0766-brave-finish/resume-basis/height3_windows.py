"""Upper bounds for aligned rank-three binary windows. Uses only integer arithmetic."""
from bisect import bisect_left
from itertools import combinations
from functools import cache
from math import isqrt
import argparse

@cache
def masks(bits):
    return sorted({sum(t) for i in range(3) for t in combinations([1<<j for j in range(bits)],i)})

@cache
def diffs(bits):
    M=masks(bits)
    return {x-y for x in M for y in M if x>y}

@cache
def patterns(bits,block):
    D=diffs(bits); result=[]
    def dfs(P,tail):
        result.append(tuple(P))
        for i,x in enumerate(tail):
            # Check multiplicity globally inside each selected pattern.
            if any(sum(t+d in P for t in P)>=2 for d in [x-c for c in P]):
                continue
            dfs(P+[x],[y for y in tail[i+1:] if y-x not in D]);
    dfs([0],[d for d in range(1,block) if d not in D]);return result

def bound(L,W,bits,stage,block=256,phase=False):
    size=L+W; mask=masks(size.bit_length());D=diffs(bits)
    weights=[bisect_left(mask,size-c)-bisect_left(mask,max(0,L-c)) for c in range(size)]
    if phase:
        weights=[w if c not in D else 0 for c,w in enumerate(weights)]
    P=patterns(bits,block); spacing=next(i for i in range(1,block) if i not in D)
    weights=weights+[0]*block
    # For each possible leftmost occupied site find max of weights over exactly
    # considered configurations with that leftmost site and diameter < block.
    # Grouping into contiguous blocks may drop constraints across boundaries.
    # This recurrence may instead start each block at its actual first site.
    dp=[0]*(size+block+1)
    for c in range(size-1,-1,-1):
        maxval=0
        for pat in P:
            v=sum(weights[c+u] for u in pat)
            maxval=max(maxval,v)
        dp[c]=max(dp[c+1],maxval+dp[c+block])
    # Also at most K total centers, because each difference occurs at most twice.
    K=(1+isqrt(1+16*(size-1)))//2
    bott=sum(sorted(weights,reverse=True)[:K]);total=min(dp[0],bott,W)
    if phase:
        k=(W-1).bit_length()
        old=(1+k) if L+(73<<stage)>=(1<<k) else (1+k+k*(k-1)//2)
        total+=old
    return total

def pick(L,s,j,block):
    for W in range(9,1400):
        if bound(L,W,s,j,block,False)>=W: continue
        yes=bound(L,W,s,j,block,True)
        if yes<W:return W,yes
    return None,None

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('L',type=int);p.add_argument('J',type=int);p.add_argument('--s0',type=int,default=7);p.add_argument('--block',type=int,default=256);args=p.parse_args();L=args.L
    for j in range(args.J):
        W,yes=pick(L,args.s0+j,j,args.block)
        if W is None:
            print('unresolved',j,L,flush=True);break
        print(j,L,W,yes,(L+W+7)/(1<<j),flush=True);L=2*(L+W+7)
