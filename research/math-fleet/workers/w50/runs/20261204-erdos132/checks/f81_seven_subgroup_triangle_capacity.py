# Exact F81, split Q=xy, three exceptional seven-palettes in order-16 subgroup.
from itertools import combinations
import json,time
q=81
def digits(a): return [(a//3**i)%3 for i in range(4)]
def encode(v): return sum((x%3)*3**i for i,x in enumerate(v))
def mul(a,b):
    w=[0]*7
    for i,x in enumerate(digits(a)):
        for j,y in enumerate(digits(b)): w[i+j]+=x*y
    for k in range(6,3,-1): w[k-4]+=w[k];w[k-3]-=w[k]
    return encode(w[:4])
M=[[mul(a,b) for b in range(q)] for a in range(q)]
S=[[encode([x-y for x,y in zip(digits(a),digits(b))]) for b in range(q)] for a in range(q)]
assert all(M[a].count(1)==1 for a in range(1,q))
def d(a,b):return M[S[a//q][b//q]][S[a%q][b%q]]
PALS=[[1,2,21,42,43,75,77],[1,2,21,43,44,76,77],[1,2,42,43,75,76,77]]
def grade(P,n=17):
    C=[0,82]+[p for p in range(q*q) if d(p,0) in P and d(p,82) in P]
    assert len(C)==len(set(C)) and d(C[0],C[1])==1
    N=len(C); pos={p:i for i,p in enumerate(C)}
    D=[[d(p,r) for r in C] for p in C]
    adj=[sum(1<<j for j in range(N) if D[i][j] in P) for i in range(N)]
    # In characteristic three, the only equilateral completion is -p-r.
    # independently check every triangle in the anchored candidate set.
    T={}
    for i,j in combinations(range(N),2):
        r=D[i][j]
        if r not in P:continue
        k=pos.get(q*S[S[0][C[i]//q]][C[j]//q]+S[S[0][C[i]%q]][C[j]%q])
        direct=[l for l in range(N) if D[i][l]==r and D[j][l]==r]
        assert direct==([] if k is None else [k])
        if k is not None:T[i,j]=T[j,i]=(k,r)
    nodes=0; leaves=0; bad=[]; triangle_prunes=0; capmax=0
    # For an eight-label lift, at most one of the seven residue labels may
    # have a monochromatic triangle. Enumerate each possible allowed color.
    for allow in P:
        def dfs(chosen,rem):
            nonlocal nodes,leaves,triangle_prunes,capmax
            nodes+=1
            need=n-len(chosen)
            if need==0:
                counts=[0]*len(P)
                for i,j in combinations(chosen,2):counts[P.index(D[i][j])]+=1
                if 0 in counts:return
                leaves+=1
                cap=sum(m//(n+1) for m in counts);capmax=max(capmax,cap)
                if cap>=7:bad.append(dict(allow=allow,sites=[C[i] for i in chosen],counts=counts,capacity=cap))
                return
            # Greedy independent color classes give safe clique upper bound.
            if rem.bit_count()<need:return
            order=[];bounds=[];left=rem;color=0
            while left:
                color+=1;avail=left
                while avail:
                    bit=avail&-avail;i=bit.bit_length()-1
                    order.append(i);bounds.append(color);left^=bit;avail^=bit;avail &= ~adj[i]
            for i,ub in zip(reversed(order),reversed(bounds)):
                if ub<need:return
                rem &= ~(1<<i)
                nr=rem&adj[i]; forbidden=0
                for j in chosen:
                    t=T.get((i,j))
                    if t is not None and t[1]!=allow:forbidden|=1<<t[0]
                triangle_prunes+=(nr&forbidden).bit_count()
                dfs(chosen+[i],nr&~forbidden)
        rem=((1<<N)-1)&~3
        t=T.get((0,1))
        if t is not None and t[1]!=allow:rem &= ~(1<<t[0])
        dfs([0,1],rem)
    return dict(palette=P,n=n,candidates=N-2,nodes=nodes,leaf_occurrences=leaves,triangle_prunes=triangle_prunes,max_capacity=capmax,survivors=bad)
if __name__=='__main__':
    for P in PALS:print(json.dumps(grade(P),sort_keys=True),flush=True)
