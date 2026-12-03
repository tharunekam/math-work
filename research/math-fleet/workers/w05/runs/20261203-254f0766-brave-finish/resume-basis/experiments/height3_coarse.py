"""Integer upper bound using all intervals of a common dyadic length."""
from itertools import combinations,combinations_with_replacement
from math import isqrt
from functools import cache
from collections import Counter
from bisect import bisect_left

@cache
def sep(s):
    M=sorted({sum(c) for j in range(3) for c in combinations([1<<i for i in range(s)],j)})
    return sorted({x-y for x in M for y in M if x>y})
@cache
def res(s):return sorted({sum(c) for j in range(3) for c in combinations_with_replacement([1<<i for i in range(s+1)],j)})

def coarse(s,W,d,shift=0):
    # Build exact max weight in each offset block via event sweep.
    event=Counter()
    for e in res(s):event[shift-e]+=1;event[shift+W-e]-=1
    vals=sorted(event);n=0;group={}
    for x,y in zip(vals,vals[1:]):
        n+=event[x]
        if n:
            for z in range(x//d,(y-1)//d+1):group[z]=max(n,group.get(z,0))
    B=Counter(group.values()); cap=2*(d-1-bisect_left(sep(s),d));den=1024
    def ub(num):
        tot=num*cap;use=0
        for b,c in B.items():
            k=(den*b+num-1)//num
            tot+=(k*den*b-num*k*(k-1)//2)*c;use+=c*k*(k-1)//2
        return tot//den,use
    low=1;high=den*max(B)+1
    while low<high:
        m=(low+high)//2
        v,c=ub(m)
        if c>cap:low=m+1
        else:high=m
    return min((ub(x)[0],x,den) for x in (max(1,low-1),low))

def minimum(s,W):
    return min((*coarse(s,W,1<<a,z),1<<a,z) for a in range(6,min(s+1,W.bit_length()+3)) for z in (0,1<<(a-1)))
if __name__=='__main__':
 import sys
 s=int(sys.argv[1]); ws=list(map(int,sys.argv[2:]))
 for w in ws:print(s,w,minimum(s,w),flush=True)
