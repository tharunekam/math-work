from fractions import Fraction as F
from itertools import combinations
from platform import python_version
U=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
def add(x,y): return (x[0]+y[0],x[1]+y[1])
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def dist(x,y):
    a,b=sub(x,y); return max(abs(a),abs(b),abs(a+b))
def dot_coeff(e): return (F(e[0])+F(e[1],2), F(e[0],2)+F(e[1]))
def ball(R): return {(i,j) for i in range(-R,R+1) for j in range(-R,R+1) if dist((i,j),(0,0))<=R}
def check(holes, expected):
    V=sorted({add(h,v) for h in holes for v in ball(2)}-holes)
    E=[(x,y) for x,y in combinations(V,2) if dist(x,y)==1]
    idx={v:i for i,v in enumerate(V)}
    def row(e, weights):
        a,b=dot_coeff(e); z=[F(0)]*(2*len(V))
        for x,w in weights.items(): z[2*idx[x]]=w*a;z[2*idx[x]+1]=w*b
        return z
    M=[row(sub(y,x),{x:F(-1),y:F(1)}) for x,y in E]
    N=[]
    for h in sorted(holes):
        ring=[add(h,e) for e in U]
        assert all(x in idx for x in ring)
        for x in ring:
            weights={v:F(-1,6) for v in ring};weights[x]+=1
            N.append(row(sub(x,h),weights))
    # Select independent columns of M by exact elimination.
    m=len(E);d=2*len(V);nr=len(N)
    A=[list(row) for row in M];piv=[];r=0
    for c in range(d):
        k=next((k for k in range(r,m) if A[k][c]),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r];p=A[r][c];A[r]=[v/p for v in A[r]]
        for k in range(r+1,m):
            if A[k][c]:
                p=A[k][c];A[k]=[a-p*b for a,b in zip(A[k],A[r])]
        piv.append(c);r+=1
    assert r==d-3
    C=[[row[c] for c in piv] for row in M];N0=[[row[c] for c in piv] for row in N]
    # Solve the exact positive definite Gram system C^T C X=N0^T.
    A=[[sum(row[i]*row[j] for row in C) for j in range(r)]+[row[i] for row in N0] for i in range(r)]
    for c in range(r):
        p=A[c][c];assert p
        A[c]=[v/p for v in A[c]]
        for k in range(r):
            if k!=c and A[k][c]:
                p=A[k][c];A[k]=[a-p*b for a,b in zip(A[k],A[c])]
    B=[[sum(A[i][r+j]*row[i] for i in range(r)) for row in C] for j in range(nr)]
    assert all(sum(B[j][k]*M[k][i] for k in range(m))==N[j][i] for j in range(nr) for i in range(d))
    G=[[sum(a*b for a,b in zip(x,y)) for y in B] for x in B]
    bound=max(sum(abs(v) for v in row) for row in G)
    # Check the integer equilibrium equations at every patch vertex.
    for x in V:
        s=[0,0]
        for e in U:
            y=add(x,e)
            if y in holes:continue
            w=1+sum(dist(x,h)==1 and dist(y,h)==1 for h in holes)
            assert 1<=w<=3
            for i in range(2):s[i]+=w*e[i]
        assert s==[0,0]
    got=(len(V),m,r,nr,nr*d,bound)
    assert got==expected,(got,expected)
    print('holes',sorted(holes),'vertices',len(V),'edges',m,'rank',r,'radial',nr,'identities',nr*d,'Gershgorin',bound)
print('Python',python_version())
check({(0,0)},(18,36,33,6,216,F(37,12)))
check({(0,0),(2,0)},(27,56,51,12,648,F(101,15)))
check({(0,0),(1,1)},(26,53,49,12,624,F(73,6)))
F0={x for x in ball(4) if (x[0]-x[1])%3==0};S=ball(3)-F0
E={tuple(sorted((x,add(x,e)))) for x in S for e in U if add(x,e) not in F0}
assert all(dist(x,y)>=2 for x,y in combinations(F0,2))
assert (len(F0),len(S),len(E),2*len(S)-len(E))==(19,24,42,6)
print('Honeycomb witness: vacancies 19, support 24, incident edges 42, nullity >=6')
print('All exact assertions passed')
