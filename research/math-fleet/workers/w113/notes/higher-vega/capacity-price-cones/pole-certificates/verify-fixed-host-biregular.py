"""Exact finite controls for rectangular transport and minimizing quotient structure."""
from fractions import Fraction as F
from itertools import combinations,product
import json
def rectangle(p,a,b):
    return max(F(0),a*(b-1+p),b*(a-1+p),p*(a+b-1))
def transports():
    count=0
    for a,b in product([F(i,8)for i in range(9)],repeat=2):
        old=F(0)
        for p in (F(i,12)for i in range(13)):
            e=rectangle(p,a,b)
            cells=[e,p*a-e,p*b-e,p*(1-a-b)+e]
            caps=[a*b,a*(1-b),(1-a)*b,(1-a)*(1-b)]
            assert all(0<=x<=c for x,c in zip(cells,caps))
            assert sum(cells)==p and cells[0]+cells[1]==p*a and cells[0]+cells[2]==p*b
            if p:
                assert e/p>=old;old=e/p
            count+=1
    return count
def configurations():
    all_edges=list(combinations(range(4),2))
    hosts=grid=optimal=0
    for w in [(1,1,1,1),(1,2,3,4),(1,2,2,3)]:
        quota=sum(w)//2
        vectors=[x for x in product(*(range(2*k+1)for k in w)) if sum(x)==2*quota]
        ends=[x for x in vectors if sum(0<a<2*k for a,k in zip(x,w))<=1]
        for mask in range(64):
            edges=[e for i,e in enumerate(all_edges) if mask>>i&1]
            adj=[{j if i==a else a for a,j in edges if i in (a,j)}for i in range(4)]
            def cost(x):return sum(x[i]*x[j]for i,j in edges)
            best=min(map(cost,ends));assert min(map(cost,vectors))==best
            hosts+=1;grid+=len(vectors)
            for x in vectors:
                if cost(x)!=best:continue
                D=[sum(x[j]for j in a)for a in adj];I={i for i in range(4) if 0<x[i]<2*w[i]}
                H={i for i in range(4) if x[i]==2*w[i]};L={i for i in range(4) if not x[i]}
                lo=max([D[i]for i in H|I],default=0);hi=min([D[i]for i in L|I],default=100)
                assert lo<=hi
                lam=F(lo+hi,2)
                assert all(D[i]==lam for i in I)
                assert all(not (adj[i]&I) for i in I)
                assert all(D[i]!=lam for i in H|L if adj[i]&I)
                assert all(not (i in H and j in L and D[i]==D[j]==lam)for i in H for j in adj[i])
                optimal+=1
    return hosts,grid,optimal
a,b,c=configurations()
print(json.dumps({'rectangle_transport_controls':transports(),'labeled_host_and_capacity_cases':a,
 'enumerated_quotient_grid_points':b,'verified_minimizing_quotients':c},indent=2))
