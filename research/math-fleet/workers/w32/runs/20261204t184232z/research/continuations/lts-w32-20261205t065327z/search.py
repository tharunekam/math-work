from math import gcd, isqrt
from functools import reduce
from itertools import combinations

BLOCKS=tuple(tuple(p for p in range(lo,hi+1) if p%4==1 and all(p%q for q in range(2,isqrt(p)+1))) for lo,hi in ((5,13),(29,61),(101,241),(401,997)))
def solve(L,d,h,parity=True):
    A=[(x,y) for x in range(L) for y in range(L) if not parity or (x+y)%2==0]
    B=[(x,y) for x in range(L) for y in range(L) if not parity or (x+y)%2==1]
    def norm(a,b):return (a[0]-b[0])**2+(a[1]-b[1])**2
    def allowed(s):
        w=1;k=0
        for block in BLOCKS:
            hit=False
            for p in block:
                if s%p==0:w*=p;hit=True
            k+=hit
        return s>0 and w>=d and k>=h
    pal={s for s in range(1,2*(L-1)**2+1,2 if parity else 1) if allowed(s)}
    N=[sum(1<<j for j,b in enumerate(B) if norm(a,b) in pal) for a in A]
    print('scope',L,d,h,'parity',parity,'vertices',len(A),len(B),'edges',sum(n.bit_count() for n in N),'envelope',sorted(pal),flush=True)
    def bits(v):
        while v:
            u=v&-v;yield u.bit_length()-1;v-=u
    def run(t,all_max=False):
        count=0;best=None;primitive=None;nodes=0
        def dfs(prefix,options,common):
            nonlocal count,best,primitive,nodes
            nodes+=1
            need=t-len(prefix)
            if need==0:
                if not all_max:return True
                for js in combinations(bits(common),t):
                    count+=1
                    s=sorted({norm(A[i],B[j]) for i in prefix for j in js});g=reduce(gcd,s)
                    rec=(len(s),s,[A[i] for i in prefix],[B[j] for j in js],g)
                    if best is None or rec<best:best=rec
                    if g==1 and (primitive is None or rec<primitive):primitive=rec
                return False
            for k,(i,c) in enumerate(options):
                if len(options)-k<need:break
                nc=common&c
                if nc.bit_count()<t:continue
                rest=[(j,nc&v) for j,v in options[k+1:] if (nc&v).bit_count()>=t] if need>1 else []
                if len(rest)<need-1:continue
                if dfs(prefix+[i],rest,nc):return True
            return False
        ok=dfs([],[(i,n) for i,n in enumerate(N) if n.bit_count()>=t],(1<<len(B))-1)
        return ok,count,best,primitive,nodes
    t=1
    while True:
        res=run(t)
        print('exist',t,res[0],res[-1],flush=True)
        if not res[0]:break
        t+=1
    res=run(t-1,True)
    print('MAX',t-1,'count',res[1],'best',res[2],'primitive',res[3],'nodes',res[-1],flush=True)
if __name__=='__main__':
    for scope in [(17,145,2),(25,145,2),(33,257,2),(25,257,2),(33,505,2)]:solve(*scope)
    for scope in [(17,145,2),(25,257,2),(25,505,2)]:solve(*scope,parity=False)
