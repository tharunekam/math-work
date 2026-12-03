"""Integer upper bounds for normalized h=3 windows; executable exploration."""
import argparse
from bisect import bisect_left
from math import isqrt
from functools import cache
import numpy as np
from height3_windows import patterns,masks,diffs

@cache
def schedule(block,bits):
    # Truncating binary universe to slots needed at this block's scale only weakens the bounds.
    return patterns(min(bits,block.bit_length()+1),block)

@cache
def forbidden(bits,size):
    return [x for x in diffs(min(bits,size.bit_length()+1)) if x<size]

def get_weights(L,W,zero,bits):
    n=L+W
    da=np.zeros(n+1,dtype=np.int16)
    for x in masks(n.bit_length()):
        lo=max(0,L-x);hi=min(n,n-x)
        if lo<hi: da[lo]+=1;da[hi]-=1
    weights=np.cumsum(da[:-1],dtype=np.int32)
    if zero: weights[forbidden(bits,n)]=0
    return weights

def cap(L,W,bits,zero,j,blocks=(128,256,512)):
    n=L+W;a=get_weights(L,W,zero,bits)
    old=0
    if zero:
        w=(W-1).bit_length()
        old=1+w if L+(73<<j)>=1<<w else 1+w+w*(w-1)//2
    allowed=W-old-1
    best=n*W
    for block in blocks:
        if block>2*n and block!=blocks[0]:continue
        # Fixed partitions. Max weight by occupancy is precomputed over patterns on actual sites.
        pats=schedule(block,bits)
        pad=np.pad(a,(0,2*block)); score={}
        for pat in pats:
            k=len(pat)
            values=sum(pad[x:x+n] for x in pat)
            if k in score:np.maximum(score[k],values,out=score[k])
            else:score[k]=values
        for i in (0,block//2,block//4,3*block//4):
            # Compute maxima in each bin with disjoint subblocks. Allowing a pattern to extend
            # out of a bin provides an upper bound (neighboring bins may be counted twice).
            binsize=block;nb=(n+i+block-1)//block
            tops={k:np.max(np.pad(v,(i,nb*block-n-i)).reshape(nb,block),axis=1) for k,v in score.items()}
            D=set(forbidden(bits,block));paircap=2*(block-1-len(D))
            # One additional generic order-two bound: number of all high centers.
            maxall=(1+isqrt(1+16*(n-1)))//2
            for lam in (0,1,2,3,4,6,8,12,16,24,32):
                for mu in (0,1,2,3,4):
                    maxbin=np.zeros(nb,dtype=int)
                    for k,v in tops.items():np.maximum(maxbin,v-lam*(k*(k-1)//2)-mu*k,out=maxbin)
                    ub=int(sum(maxbin))+lam*paircap+mu*maxall
                    best=min(best,ub)
                    if best<=allowed:return best+old
    return best+old

def both(L,W,s,j,blocks):
    a=cap(L,W,s,True,j,blocks)
    if a>=W:return a
    return max(a,cap(L,W,s,False,j,blocks))

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('L',type=int);p.add_argument('J',type=int);p.add_argument('--stage',type=int,default=0);p.add_argument('--s0',type=int,default=7);p.add_argument('--blocks',default='128,256,512');args=p.parse_args();L=args.L
    blocks=tuple(map(int,args.blocks.split(',')))
    for j in range(args.stage,args.J):
        W=16
        while True:
            ub=both(L,W,args.s0+j,j,blocks)
            if ub<W:break
            W=max(W+1,int(W*1.12))
            if W>400000:raise SystemExit('window not found')
        print(j,L,W,ub,(L+W+7)/(1<<j),flush=True); L=2*(L+W+7)
