"""Replay an exact two-mark mass transport on every primitive row at odd primes."""
import json
from collections import deque
from math import isqrt
import sys


def solve(p):
    assert p >= 3 and all(p % q for q in range(2,isqrt(p)+1))
    N=p*p-1; M=N-p; mass=16*M; e=16*p; delta=(p+1)*e-mass
    vertices=[(c,d) for c in range(p) for d in range(p) if c or d]
    flow={x:[0,0,0,0] for x in vertices}
    def nxt(x,s):
        c,d=x
        return [(d,-c%p),(-d%p,c),(c,(d+c)%p),(c,(d-c)%p)][s]
    def add(x,s,v):
        assert v>=0;flow[x][s]+=v
    add((1,0),0,mass//2);add((1,0),1,mass//2)
    add((1,1),1,mass);add((1,p-1),0,mass)
    for c in range(2,p-1):
        add((1,c),0,mass//2);add((1,c),1,mass//2)
        add((p-1,c),0,delta//2);add((p-1,c),1,delta//2)
        add((c,0),1,e)
    # The nodes (0,+1),(0,-1) and (-1,0) mediate the short-field correction.
    if mass//2>=e:
        add((0,1),1,mass//2-e);add((0,p-1),0,mass//2-e)
    else:
        add((p-1,0),0,e-mass//2);add((p-1,0),1,e-mass//2)
    def balance():
        b={x:0 for x in vertices}
        for u,fs in flow.items():
            for s,amount in enumerate(fs):
                if amount:b[u]-=amount;b[nxt(u,s)]+=amount
        return b
    b=balance()
    for c in range(2,p):
        row=[(c,j*c%p) for j in range(p)]
        pref=[];total=0
        for v in row:
            total+=b[v]-e;pref.append(total)
        assert total==0
        center=(min(pref)+max(pref))//2
        for i,v in enumerate(row):
            value=pref[i]-center
            if value>0:add(v,2,value)
            if value<0:add(row[(i+1)%p],3,-value)
    b=balance()
    peak=0
    for x,Q in flow.items():
        out=sum(Q); assert all(v%2==0 for v in Q)
        target=0 if x[0]==1 else mass+e
        assert mass+b[x]==target and sum(Q)//2<=min(mass,(mass+target)//2)
        if x[0]!=1:peak=max(peak,out)
    # For p>=11 the closed one-step Hall obstruction is uniform in p.
    A={(1,d%p)for d in [-1,0,1]} | {(0,1),(0,p-1)} | {(p-1,d%p)for d in [-1,0,1]}
    neighbors={y for x in A for y in [x]+[nxt(x,s)for s in range(4)] if y[0]!=1}
    if p>=11:assert len(A)==8 and len(neighbors)==7 and len(neighbors)*N<len(A)*M
    return dict(prime=p,primitiveRows=N,allowedRows=M,startingMassPerRow=mass,
                demandPerAllowedRow=mass+e,largestOrdinaryOutgoing=peak,
                totalRoutedMarkMass=sum(sum(f)for f in flow.values()),
                hallSource=len(A),hallNeighbors=len(neighbors))

def exact_small(p):
    # Integer max flow gives the true radius-one answer in the small fields.
    vertices=[(c,d)for c in range(p)for d in range(p)if c or d]
    allowed=[v for v in vertices if v[0]!=1]
    N=len(vertices);M=len(allowed);end=N+M;src=end+1
    graph=[[] for _ in range(src+1)]
    def add(u,v,c):
        graph[u].append([v,c,len(graph[v])]);graph[v].append([u,0,len(graph[u])-1])
    ids={v:N+i for i,v in enumerate(allowed)}
    for i,(c,d) in enumerate(vertices):
        add(src,i,M)
        for y in {(c,d),(d,-c%p),(-d%p,c),(c,(d+c)%p),(c,(d-c)%p)}:
            if y in ids:add(i,ids[y],N*M)
    for j in range(N,N+M):add(j,end,N)
    value=0
    while True:
        par={src:None};Q=deque([src])
        while Q and end not in par:
            x=Q.popleft()
            for j,(y,cap,rev) in enumerate(graph[x]):
                if cap and y not in par:par[y]=(x,j);Q.append(y)
        if end not in par:break
        y=end;amount=N*M
        while y!=src:x,j=par[y];amount=min(amount,graph[x][j][1]);y=x
        y=end
        while y!=src:
            x,j=par[y];e=graph[x][j];e[1]-=amount;graph[y][e[2]][1]+=amount;y=x
        value+=amount
    answer=dict(prime=p,oneStepFlow=value,requiredFlow=N*M,possible=value==N*M)
    if value<N*M:
        A=[v for i,v in enumerate(vertices) if i in par]
        B=[v for j,v in enumerate(allowed,start=N) if j in par]
        assert len(A)*M>len(B)*N
        answer.update(residualSources=A,residualTargets=B)
    return answer

if __name__=='__main__':
    last=int(sys.argv[1]) if len(sys.argv)>1 else 61
    for p in range(3,last+1,2):
        if all(p%q for q in range(2,isqrt(p)+1)):print(json.dumps(solve(p)))
    for p in [2,3,5,7,11]:print(json.dumps(exact_small(p)))
