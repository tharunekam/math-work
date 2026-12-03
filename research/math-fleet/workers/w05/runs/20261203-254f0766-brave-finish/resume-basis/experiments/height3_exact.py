"""Exact small-width coverage obstruction using bitset branch and bound."""
from itertools import combinations
from functools import cache
from bisect import bisect_left
from height3_windows import masks,diffs
from time import monotonic
import sys

class Cutoff(Exception):pass

def cancover(L,W,s,phase,oldoffset=None,limit=500000):
    # oldoffset denotes n-B normalized when t=L, taken modulo 2^w for low digits.
    qs=masks((L+W).bit_length()); forbidden=diffs(min(s,(L+W).bit_length()+1));full=(1<<W)-1
    allowedtarget=full
    if phase and oldoffset is not None:
        p2=(W-1).bit_length();mask=(1<<p2)-1
        old=sum(1<<i for i in range(W) if ((oldoffset+i)&mask).bit_count()<=1)
        allowedtarget &=~old
    cs=[];covers=[]
    for c in range(L+W):
        if phase and c in forbidden:continue
        ls=sorted(x for x in qs[bisect_left(qs,max(0,L-c)):bisect_left(qs,L+W-c)])
        m=sum(1<<(c+x-L) for x in ls)&allowedtarget
        if m:cs.append(c);covers.append(m)
    pos={c:i for i,c in enumerate(cs)};n=len(cs);allc=(1<<n)-1
    conflicts=[]
    for i,c in enumerate(cs):
        bad=1<<i
        for d in forbidden:
            if c+d in pos:bad|=1<<pos[c+d]
            if c-d in pos:bad|=1<<pos[c-d]
        conflicts.append(bad)
    cand=[0]*W
    for i,m0 in enumerate(covers):
        m=m0
        while m:
            t=m&-m;m-=t;cand[t.bit_length()-1]|=1<<i
    calls=0
    def dfs(left,av):
        nonlocal calls
        calls+=1
        if calls>limit:raise Cutoff
        if not left:return True
        m=left;best=None;ks=10**9
        while m:
            t=m&-m;m-=t
            v=cand[t.bit_length()-1]&av;k=v.bit_count()
            if not k:return False
            if k<ks:best=v;ks=k
        while best:
            b=best&-best;best-=b;i=b.bit_length()-1
            if dfs(left&~covers[i],av&~conflicts[i]):return True
        return False
    try:ans=dfs(allowedtarget,allc)
    except Cutoff: ans=None
    return ans,calls

if __name__=='__main__':
    L,W,s=map(int,sys.argv[1:4]);start=monotonic();lim=int(sys.argv[4]) if len(sys.argv)>4 else 1000000
    an,n=cancover(L,W,s,False,limit=lim);print('offphase',an,n,monotonic()-start,flush=True)
    if an is False:
        for m in range(1<<(W-1).bit_length()):
            a,n=cancover(L,W,s,True,m,lim)
            if a is not False: print('phasezero',m,a,n,monotonic()-start,flush=True);break
        else:print('allzero excluded',monotonic()-start,flush=True)
