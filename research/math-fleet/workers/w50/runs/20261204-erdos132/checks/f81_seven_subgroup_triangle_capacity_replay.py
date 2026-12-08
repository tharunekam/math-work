# Independent fixed-edge normalization and plain include/exclude search.
import json
from itertools import combinations
q=81
def enc(a):return sum((v%3)*3**i for i,v in enumerate(a))
def dec(a):return [(a//3**i)%3 for i in range(4)]
def add(a,b):return enc([x+y for x,y in zip(dec(a),dec(b))])
def sub(a,b):return enc([x-y for x,y in zip(dec(a),dec(b))])
def mul(a,b):
    out=0
    for x in dec(b):
        for _ in range(x):out=add(out,a)
        u,v,w,z=dec(a);a=enc([z,u-z,v,w])
    return out
M=[[mul(a,b) for b in range(q)] for a in range(q)]
S=[[sub(a,b) for b in range(q)] for a in range(q)]
def d(a,b):return M[S[a//q][b//q]][S[a%q][b%q]]
PALS=[[1,2,21,42,43,75,77],[1,2,21,43,44,76,77],[1,2,42,43,75,76,77]]
for P in PALS:
    # Use anchor (2,2) instead of (1,1); 2*2=1.
    C=[0,164]+[p for p in range(q*q) if d(p,0) in P and d(p,164) in P]
    N=len(C);D=[[d(a,b) for b in C] for a in C];A=[sum(1<<j for j in range(N) if D[i][j] in P) for i in range(N)]
    T={(i,j):sum(1<<k for k in range(N) if D[i][k]==D[j][k]==D[i][j]) for i in range(N) for j in range(N) if D[i][j] in P}
    stats=[0,0,0]; bad=[]
    for allow in P:
        def dfs(chosen,rem):
            stats[0]+=1;need=17-len(chosen)
            if need==0:
                counts=[sum(D[i][j]==r for i,j in combinations(chosen,2)) for r in P]
                if min(counts)==0:return
                stats[1]+=1;cap=sum(c//18 for c in counts);stats[2]=max(stats[2],cap)
                if cap>=7:bad.append([allow,[C[i] for i in chosen],counts])
                return
            # Degree peeling and include/exclude; no coloring bound.
            while rem.bit_count()>=need:
                old=rem;cur=rem
                while cur:
                    b=cur&-cur;cur-=b;i=b.bit_length()-1
                    if (A[i]&rem).bit_count()<need-1:rem^=b
                if rem==old:break
            while rem.bit_count()>=need:
                cur=rem;i=-1;best=-1
                while cur:
                    b=cur&-cur;cur-=b;j=b.bit_length()-1;k=(A[j]&rem).bit_count()
                    if k>best:best=k;i=j
                rem &= ~(1<<i);nr=rem&A[i]
                for j in chosen:
                    if D[i][j]!=allow:nr &= ~T[i,j]
                dfs(chosen+[i],nr)
        rem=((1<<N)-1)&~3
        if allow!=1:rem &= ~T[0,1]
        dfs([0,1],rem)
    print(json.dumps(dict(palette=P,nodes=stats[0],leaf_occurrences=stats[1],max_capacity=stats[2],survivors=bad),sort_keys=True),flush=True)
