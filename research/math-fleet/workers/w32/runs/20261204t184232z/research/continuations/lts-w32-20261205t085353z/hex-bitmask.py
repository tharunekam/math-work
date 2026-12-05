from math import isqrt
from itertools import combinations
import json
def q(x,y):return x*x+x*y+y*y
def shell(s):
    R=2*isqrt(max(s))+2
    return sorted((x,y) for x in range(-R,R+1) for y in range(-R,R+1) if q(x,y) in s)
def solve(S,t):
    D=shell(set(S)); A=sorted({(x+u,y+v) for x,y in D for u,v in D}); idx={a:i for i,a in enumerate(A)}
    adj=[sum(1<<idx[(x+u,y+v)] for u,v in D) for x,y in D]; origin=1<<idx[(0,0)]
    nodes=0
    def bits(b):
        while b:
            v=b&-b;yield v.bit_length()-1;b-=v
    def dfs(js,C,opts):
        nonlocal nodes
        nodes+=1;need=t-len(js)
        if not need:
            B=[D[j] for j in js]; AA=[(0,0)]+[A[i] for i in bits(C&~origin)][:t-1]
            h={}
            for x,y in AA:
                for u,v in B:
                    d=q(x-u,y-v);h[d]=h.get(d,0)+1
            assert len(AA)==len(B)==t and not set(AA)&set(B) and set(h)<=set(S)
            return dict(A=AA,B=B,hist=sorted(h.items()))
        for k,j in enumerate(opts):
            if len(opts)-k<need:break
            E=C&adj[j]
            if E.bit_count()<t:continue
            rest=[v for v in opts[k+1:] if (E&adj[v]).bit_count()>=t] if need>1 else []
            if len(rest)<need-1:continue
            w=dfs(js+[j],E,rest)
            if w:return w
        return None
    return dfs([], (1<<len(A))-1, list(range(len(D)))),nodes
if __name__=='__main__':
    U=sorted({q(x,y) for x in range(-10,11) for y in range(-10,11) if 0<q(x,y)<=49 and q(x,y)%3==1})
    print('universe',U,flush=True)
    rows=[]
    for k in [2,3,4,5,6]:
        for S in combinations(U,k):
            w,nodes=solve(S,2*k+1);rows.append(dict(S=S,t=2*k+1,nodes=nodes,witness=w))
        print(k,'scopes',sum(len(r['S'])==k for r in rows),'positive',sum(len(r['S'])==k and r['witness'] is not None for r in rows),flush=True)
    with open('hex-results.json','w') as f:json.dump(rows,f,indent=2)
