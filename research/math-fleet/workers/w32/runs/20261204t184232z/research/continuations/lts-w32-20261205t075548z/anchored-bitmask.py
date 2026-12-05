from math import isqrt,gcd
from functools import reduce
from itertools import combinations
import json

def norms(S):
    R=isqrt(max(S)); return sorted((x,y) for x in range(-R,R+1) for y in range(-R,R+1) if x*x+y*y in S)
def noncol(P):
    if len(P)<3:return False
    (x,y),(u,v)=P[:2]
    return any((u-x)*(b-y)!=(v-y)*(a-x) for a,b in P[2:])
def solve(S,t):
    D=norms(set(S))
    A=sorted({(x+u,y+v) for x,y in D for u,v in D}); idx={a:i for i,a in enumerate(A)}
    adj=[sum(1<<idx[(x+u,y+v)] for u,v in D) for x,y in D]
    origin=1<<idx[(0,0)]
    nodes=0
    def bits(b):
        while b:
            v=b&-b;yield v.bit_length()-1;b-=v
    def dfs(js,C,opts):
        nonlocal nodes
        nodes+=1;need=t-len(js)
        if not need:
            B=[D[j] for j in js]
            if not noncol(B):return None
            P=[A[i] for i in bits(C&~origin)]
            if not noncol([(0,0)]+P):return None
            for subset in combinations(P,t-1):
                AA=[(0,0),*subset]
                if not noncol(AA):continue
                hist={}
                for x,y in AA:
                    for u,v in B:
                        s=(x-u)**2+(y-v)**2;hist[s]=hist.get(s,0)+1
                assert len(AA)==len(B)==t and not set(AA)&set(B) and set(hist)<=set(S)
                if reduce(gcd,hist)==1:return {'A':AA,'B':B,'histogram':hist}
            return None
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

def tagged(s):
    blocks=[(5,13),(29,61),(101,241),(401,997)]
    p=[i for i in range(5,998,4) if all(i%j for j in range(2,isqrt(i)+1))]
    hits=[any(s%q==0 and lo<=q<=hi for q in p) for lo,hi in blocks]
    return sum(hits)>=2

if __name__=='__main__':
    rows=[]
    for base,t in [([505,533,565],4),([505,533,565],5),([265,1325,2385],6),([65,101,109,145],7),([65,101,109,145],6)]:
        cand=[0] if t==4 else [v for v in range(1,2049,2) if v not in base and tagged(v) and norms({v})]
        for v in cand:
            S=sorted(set(base+([v] if v else [])))
            if reduce(gcd,S)!=1:continue
            w,nodes=solve(S,t);rows.append({'S':S,'t':t,'nodes':nodes,'witness':w})
    base=[65,101,109,145]
    S={x*x+y*y for x in range(65) for y in range(65) if 0<x*x+y*y<=4096 and (x+y)%2==1}
    extended=[]
    for v in sorted(S-set(base)):
        w,n=solve(sorted(base+[v]),7);extended.append({'S':sorted(base+[v]),'t':7,'nodes':n,'witness':w})
    print(json.dumps({'rows':rows,'extended':extended},indent=2))
