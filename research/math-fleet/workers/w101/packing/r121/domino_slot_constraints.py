"""Screen prescribed macro-square layouts against independent square anchors by exact area."""
from collections import Counter,defaultdict
from itertools import combinations_with_replacement
from math import isqrt

def anchors_for(sides, full, target, required, maximum_groups):
    byside=defaultdict(list)
    for m,s in sides.items():
        if m<full and s*s<=target:byside[s].append(m)
    sizes=sorted(byside)
    def mask_choices(assigned, depth, used, boards):
        if depth==len(assigned):
            if used&required==required:yield used,boards[:]
            return
        s=assigned[depth]
        candidates=byside[s]
        for m in candidates:
            if (m&used) or (depth and s==assigned[depth-1] and m<=boards[-1]):continue
            if depth+1==len(assigned) and ((used|m)&required)!=required:continue
            yield from mask_choices(assigned,depth+1,used|m,boards+[m])
    def side_choices(needed, lo, depth, chosen):
        if depth==1:
            s=isqrt(needed)
            if s*s==needed and s>=lo and s in byside:yield chosen+[s]
            return
        for s in sizes:
            if s<lo:continue
            if depth*s*s>needed:break
            yield from side_choices(needed-s*s,s,depth-1,chosen+[s])
    for count in range(1,maximum_groups+1):
        for ss in side_choices(target,1,count,[]):
            yield from mask_choices(ss,0,0,[])

def feasible_sizes(mask,sizes):
    available=[k for k in range(1,mask.bit_length()+1) if mask>>(k-1)&1]
    total=sum(k*(k+1) for k in available)
    if len(available)<sum(1 if h==1 else 2 for h in sizes):return False
    if any(h==1 for h in sizes) and not mask&1:return False
    have=0;idx=0;demand=0;dp=1
    for h in sorted(sizes):
        while idx<len(available) and available[idx]<=h:
            k=available[idx];a=k*(k+1);have+=a;dp|=dp<<(a//2);idx+=1
        demand+=2*h*h
        if have<demand or not (dp>>(h*h))&1:return False
    return have==total==demand

"""Check specific macro-slot inventories by exact subset sums and rectangular geometry."""
from functools import lru_cache
from math import isqrt

def bits(m):
    while m:
        b=m&-m;yield b.bit_length();m^=b

@lru_cache(maxsize=100000)
def possible_area(h, available):
    dp=1
    for k in bits(available&((1<<h)-1)):
        dp |= dp<<(k*(k+1)//2)
    return (dp>>(h*h))&1

@lru_cache(maxsize=200000)
def pack(h,mask):
    labels=tuple(sorted(bits(mask),reverse=True))
    if len(labels)==1:
        return ((1,0,0,1,2),) if h==1 and labels==(1,) else ()
    if len(labels)==2:
        return ((h-1,0,0,h,h-1),(h,0,h-1,h,h+1)) if labels==(h,h-1) else ()
    # Necessary boundary partitions in each direction (each tile at most once).
    reach=1
    for k in labels:reach|=(reach<<k)|(reach<<(k+1))
    if not (reach>>h)&1 or not (reach>>(2*h))&1:return ()
    y0=[0]*h;placement=[];explored=0
    def go(remaining):
        nonlocal explored
        if not remaining:return min(y0)==2*h
        if explored>=75000:raise TimeoutError
        explored+=1
        valleys=[]
        i=0
        while i<h:
            j=i+1
            while j<h and y0[j]==y0[i]:j+=1
            if y0[i]<2*h and (i==0 or y0[i-1]>y0[i]) and (j==h or y0[j]>y0[i]):
                valleys.append((j-i,-y0[i],i))
            i=j
        if not valleys:return False
        width,yy,x=min(valleys);y=-yy
        length=1;mn=min(remaining)
        for k in remaining:length|=(length<<k)|(length<<(k+1))
        if not (length>>width)&1:return False
        for k in remaining:
            for w,H in ((k,k+1),(k+1,k)):
                if w>width or y+H>2*h or 0<width-w<mn or 0<2*h-y-H<mn:continue
                if not (length>>(width-w))&1:continue
                if placement and x in (0,h-w) and y in (0,2*h-H) and k>placement[0][0]:continue
                y0[x:x+w]=[y+H]*w;placement.append((k,x,y,w,H))
                if go(tuple(z for z in remaining if z!=k)):return True
                placement.pop();y0[x:x+w]=[y]*w
        return False
    return tuple(placement) if go(labels) else ()

def solve_case(hs,goal,limit):
    hs=sorted(hs)
    used=[];checked=0;area_options=0;unknown=0
    idxlim=len(hs)
    @lru_cache(maxsize=20000)
    def enter(i,mask):
        nonlocal checked,area_options,unknown
        if not mask:return i==idxlim
        rem=list(bits(mask))
        if i>=idxlim or len(rem)<sum(1 if h==1 else 2 for h in hs[i:]):return False
        have=demand=j=0
        for h in hs[i:]:
            while j<len(rem) and rem[j]<=h:
                k=rem[j];have+=k*(k+1);j+=1
            demand+=2*h*h
            if have<demand or not possible_area(h,mask):return False
        h=hs[i];max_count=len(rem)-sum(1 if x==1 else 2 for x in hs[i+1:])
        ls=list(reversed([k for k in rem if k<=h]))
        target=h*h
        dp=[1]*(len(ls)+1)
        for j in range(len(ls)-1,-1,-1):dp[j]=dp[j+1]|dp[j+1]<<(ls[j]*(ls[j]+1)//2)
        def attempt(sub):
            nonlocal checked,area_options,unknown
            area_options+=1
            if area_options>limit:raise RuntimeError('budget')
            try:coords=pack(h,sub)
            except TimeoutError:unknown+=1;return False
            if not coords:return False
            checked+=1;used.append((h,sub,coords))
            if enter(i+1,mask^sub):return True
            used.pop();return False
        if i+1==idxlim:return attempt(mask)
        def rec(j,need,chosen,count):
            if need==0:return attempt(chosen)
            if j==len(ls) or count>=max_count or not (dp[j]>>need)&1:return False
            k=ls[j];v=k*(k+1)//2
            if v<=need and rec(j+1,need-v,chosen|(1<<(k-1)),count+1):return True
            return rec(j+1,need,chosen,count)
        return rec(0,target,0,0)
    try:success=enter(0,goal);capped=False
    except RuntimeError:capped=True;success=False
    return (used if success else None),{'geometric_halves':checked,'area_tests':area_options,'timed_out':unknown,'capped':capped}
