"""Enumerate the exact positive-site degree polytope on the original Vega host."""
import json
import sys
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from functools import reduce
from pathlib import Path


def physical(i,c,p):
    g=3*i-1
    a=g-1
    sites=[u for u in range(g+8) if not(c and u==2*i-1) and not(p and u==g+7)]
    external=[a,a-p-c,a-1,a-p,a-c,a-1-p,1+p,1-p]
    def edge(u,v):
        if u>v: return edge(v,u)
        if v<g: return i<=v-u<=2*i-1
        if u<g: return v<g+6 and (v-g)%3==u//i
        if v<g+6: return v-u in (1,5)
        if u<g+6: return (u-g)%2==v-g-6
        return u!=v
    w=[external[j-g] if j>=g else 1+c if j==0 else 3-c if j==i-1 else 1-c if j==2*i-1 else 3 for j in sites]
    A=[[int(edge(u,v)) for v in sites]for u in sites]
    return dict(i=i,c=c,p=p,sites=sites,w=w,d=3*a-c-p,A=A)


def inverse(a):
    n=len(a)
    m=[[F(z) for z in row]+[F(i==j) for j in range(n)]for i,row in enumerate(a)]
    for j in range(n):
        t=next(t for t in range(j,n) if m[t][j])
        m[j],m[t]=m[t],m[j]
        v=m[j][j]
        m[j]=[z/v for z in m[j]]
        for i in range(n):
            if i!=j and m[i][j]:
                v=m[i][j]
                m[i]=[u-v*w for u,w in zip(m[i],m[j])]
    return [r[n:] for r in m]


def det(a):
    if not a: return 1
    if len(a)==1:return a[0][0]
    if len(a)==2:return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    return sum((-1)**j*x*det([r[:j]+r[j+1:]for r in a[1:]])for j,x in enumerate(a[0]) if x)


def exact_vertices(data):
    w,A,d=data['w'],data['A'],data['d']
    n=len(w); B=inverse(A)
    columns=[]
    for j in range(n):
        v=[(F(w[i],d)+B[i][j]/w[j])/3 for i in range(n)]
        l=lcm(*(q.denominator for q in v))
        columns.append(([int(q*l) for q in v],l))
    bad=[i for i in range(n) if any(num[i]<0 for num,_ in columns)]
    points={}
    for k in range(1,len(bad)+2):
        for F0 in combinations(bad,k-1):
            for S in combinations(range(n),k):
                m=[[columns[j][0][i] for j in S] for i in F0]
                if any(not any(v>0 for v in r) or not any(v<0 for v in r) for r in m): continue
                z=[(-1)**j*det([r[:j]+r[j+1:] for r in m])for j in range(k)]
                if all(x<0 for x in z):z=[-x for x in z]
                if min(z)<=0:continue
                q=[sum(columns[j][0][i]*v for j,v in zip(S,z)) for i in range(n)]
                if min(q)<0:continue
                den=sum(columns[j][1]*v for j,v in zip(S,z))
                g=reduce(gcd,q,den); den//=g;q=[v//g for v in q]
                assert sum(q)==den
                assert all(3*sum(x*y for x,y in zip(row,q))>=den for row in A)
                points[tuple(q),den]=dict(num=q,den=den,slack_support=list(S),extra_tight=list(F0))
    return dict(data,raw_columns=[dict(num=a,den=b)for a,b in columns],nontrivial_physical_inequalities=bad,vertices=list(points.values()))


if __name__=="__main__":
    target=Path(sys.argv[1]); target.mkdir(parents=True,exist_ok=True)
    for part in [int(k) for k in sys.argv[2:]]:
        for c in range(2):
            for p in range(2):
                H=exact_vertices(physical(part,c,p))
                (target/f'host-{part}-{c}{p}.json').write_text(json.dumps(H,separators=(',',':'))+'\n')
                print(part,c,p,len(H['vertices']),flush=True)
