from fractions import Fraction as F
from itertools import combinations, product
import json

def lower(p,a,b):
    return max(0,a*(b-1+p),b*(a-1+p),p*(a+b-1))

def defect_test():
    count=0
    for m in range(512):
        e=[[(m>>(3*i+j))&1 for j in range(3)] for i in range(3)]
        p=F(sum(map(sum,e)),9)
        dr=sum(abs(F(sum(row),3)-p) for row in e)/6
        dc=sum(abs(F(sum(row),3)-p) for row in zip(*e))/6
        for a,b in product(range(8),repeat=2):
            actual=F(sum(e[i][j] for i,j in product(range(3),repeat=2) if a>>i&1 and b>>j&1),9)
            assert actual+dr+dc>=lower(p,F(a.bit_count(),3),F(b.bit_count(),3))
            count+=1
    return count

def rounding_test():
    # Two neutral full, two neutral empty, two partial, two fixed anchor sites.
    w=[11,10,12,10,15,10,14,12]
    z=[11,10,0,0,6,3,14,0]
    edges=[(i,j) for i,j in combinations(range(8),2) if i>=6 or j>=6 or (i,j) in [(0,1),(2,3)]]
    c={(i,j):F(23+((11*i+5*j)%19),46) for i,j in edges}
    def q(x):return sum(c[i,j]*x[i]*x[j] for i,j in edges)
    def affine(x):return q(z)+sum(c[i,j]*(z[i]*(x[j]-z[j])+z[j]*(x[i]-z[i])) for i,j in edges)
    count=0
    for l0,l1,g0,g1 in product(range(3),repeat=4):
        L=l0+l1;G=g0+g1;delta=L-G
        y=[11-l0,10-l1,g0,g1,6+F(delta,2),3+F(delta,2),14,0]
        lp=[(0,F(l0,L)),(1,F(l1,L))] if L else [(0,F(1))]
        gp=[(2,F(g0,G)),(3,F(g1,G))] if G else [(2,F(1))]
        exp=[F(0)]*8;val=0
        for (i,pi),(j,pj) in product(lp,gp):
            r=y.copy();r[:4]=[11,10,0,0];r[i]-=L;r[j]+=G
            assert all(0<=v<=u for v,u in zip(r,w)) and sum(r)==sum(z)
            assert q(r)==affine(r)
            for k in range(8):exp[k]+=pi*pj*r[k]
            val+=pi*pj*q(r)
        assert exp==y and val==affine(y)
        count+=1
    return count

def physical_grid():
    w=(2,3,2,3);Q=5
    points=[x for x in product(*(range(v+1) for v in w)) if sum(x)==Q]
    endpoints=[x for x in points if sum(0<v<u for v,u in zip(x,w))<=1]
    count=0
    for mask in range(64):
        edges=[(i,j) for k,(i,j) in enumerate(combinations(range(4),2)) if mask>>k&1]
        for shift in range(3):
            p={(i,j):1-F(1+(3*i+j+shift)%6,2000) for i,j in edges}
            c={(i,j):1+(2*i+j+shift)%3 for i,j in edges}
            best=min(sum(c[e]*p[e]*x[e[0]]*x[e[1]] for e in edges) for x in endpoints)
            for x in points:
                val=sum(c[i,j]*w[i]*w[j]*lower(p[i,j],F(x[i],w[i]),F(x[j],w[j])) for i,j in edges)
                assert val>=best
                count+=1
    return count

print(json.dumps({'arbitrary_block_rectangle_checks':defect_test(),'heterogeneous_neutral_roundings':rounding_test(),'four_site_quotient_tests':physical_grid()},indent=2))
