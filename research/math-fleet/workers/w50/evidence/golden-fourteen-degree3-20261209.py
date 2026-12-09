from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter
import json
# Independent K arithmetic in basis (1,t), t^2=3t-1.
Z=(F(0),F(0)); O=(F(1),F(0))
def K(x,y=0): return F(x),F(y)
def add(x,y): return x[0]+y[0],x[1]+y[1]
def neg(x): return -x[0],-x[1]
def sub(x,y): return add(x,neg(y))
def mul(x,y): return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]+3*x[1]*y[1]
def scale(x,n): return x[0]*n,x[1]*n
def div(x,y):
    c=(y[0]+3*y[1],-y[1]); n=mul(c,y); assert n[1]==0 and n[0]!=0
    return scale(mul(x,c),1/n[0])
def vadd(x,y):return tuple(add(a,b) for a,b in zip(x,y))
def vsub(x,y):return tuple(sub(a,b) for a,b in zip(x,y))
def vscale(x,c):return tuple(mul(a,c) for a in x)
def dot(x,y):return add(mul(x[0],y[0]),mul(x[1],y[1]))
def det(x,y):return sub(mul(x[0],y[1]),mul(x[1],y[0]))
# independent finite field multiplication using convolution then descending reduction x^4=2x+1.
def digits(x):return [(x//3**j)%3 for j in range(4)]
def enc(v):return sum((v[j]%3)*3**j for j in range(4))
def ffmul(x,y):
    v=[0]*7
    for i,a in enumerate(digits(x)):
        for j,b in enumerate(digits(y)):v[i+j]+=a*b
    for j in range(6,3,-1):v[j-4]+=v[j];v[j-3]+=2*v[j]
    return enc(v)
def norm(x):
    y=x
    for _ in range(9):y=ffmul(y,x)
    return y
def diff(x,y):return enc([a-b for a,b in zip(digits(x),digits(y))])
CASES=[('A',[0,1,3,5,10,23,27,29,34,43,57],[(1,0),(-1,3),(1,2),(-1,5),(0,1),(1,1),(-1,4)]),('B',[0,1,3,11,14,35,39,43,56,65,71],[(1,0),(8,-3),(4,-1),(11,-4),(15,-5),(1,1),(29,-11)])]
for name,ids,coeff in CASES:
    # Use undoubled squared distances, unlike the previous computation.
    old=set(K(*p) for p in coeff); pal=dict(zip([1,2,43,44,75,76,77],map(lambda p:K(*p),coeff)))
    D=[[Z if i==j else pal[norm(diff(i,j))] for j in ids] for i in ids]
    def g(i,j):return sub(add(D[0][i],D[0][j]),D[i][j])
    G,H,J=g(1,1),g(1,2),g(2,2); delta=sub(mul(G,J),mul(H,H)); N=scale(delta,2)
    V=[(g(1,i),g(2,i)) for i in range(11)]
    def L(x):return (sub(mul(J,x[0]),mul(H,x[1])),sub(mul(G,x[1]),mul(H,x[0])))
    def B(x,y):return div(dot(L(x),y),N)
    def dist(x,y):return B(vsub(x,y),vsub(x,y))
    assert all(dist(V[i],V[j])==D[i][j] for i,j in product(range(11),repeat=2))
    max_collinear=max(sum(det(vsub(V[j],V[i]),vsub(v,V[i]))==Z for v in V) for i,j in combinations(range(11),2))
    assert max_collinear<=4
    # A line is represented as l.x=r with first nonzero coefficient 1.
    lines={}
    for i,j in combinations(range(11),2):
        l=vscale(L(vsub(V[j],V[i])),K(2));r=sub(dot(L(V[j]),V[j]),dot(L(V[i]),V[i]));p=l[0] if l[0]!=Z else l[1]
        key=tuple(div(v,p) for v in (*l,r));lines.setdefault(key,[]).append((i,j))
    assert max(map(len,lines.values()))==4
    # Independent all-old audit.
    def intersect(l,r,m,s):
        E=det(l,m);assert E!=Z
        return div(sub(mul(r,m[1]),mul(l[1],s)),E),div(sub(mul(l[0],s),mul(r,m[0])),E)
    l=vscale(L(V[1]),K(2));m=vscale(L(V[2]),K(2)); allold=[]
    for r,s,t in product(old,repeat=3):
        x=intersect(l,mul(N,add(D[0][1],sub(r,s))),m,mul(N,add(D[0][2],sub(r,t))))
        if dist(x,V[0])==r and all(dist(x,y) in old for y in V):allold.append(x)
    assert not allold
    # A trajectory W+U*z; polynomial in z, represented by coefficients (constant, linear, quadratic).
    zero=(Z,Z)
    def poly(p,q):
        w=vsub(p[0],q[0]);u=vsub(p[1],q[1]);return B(w,w),scale(B(w,u),2),B(u,u)
    base=[(v,zero) for v in V]
    def palette(p):return set(poly(p,q) for q in base)
    ex=[]
    for (l0,l1,r),pairs in sorted(lines.items()):
        if len(pairs)!=4:continue
        # parameterize using x=r/l0 - (l1/l0)*z when possible, otherwise y=r/l1.
        if l0!=Z: W=(div(r,l0),Z);U=(neg(div(l1,l0)),O)
        else: W=(Z,div(r,l1));U=(O,Z)
        C=palette((W,U));assert len(C)==7
        slopes=Counter(p[1] for p in C);assert max(slopes.values())<=5
        ex.append((W,U,C,slopes))
    report=[]
    for W,U,C,slopes in ex:
        # For each other line solve affine reparameterization by matching two distinct slopes.
        traj=set()
        for w,u,c,_ in ex:
            p,q=next((p,q) for p,q in combinations(sorted(c),2) if p[1]!=q[1])
            for r,s in permutations(sorted(C),2):
                if r[1]==s[1]:continue
                alpha=div(sub(r[1],s[1]),sub(p[1],q[1]));beta=div(sub(div(r[1],alpha),p[1]),scale(p[2],2))
                cand=(vadd(w,vscale(u,beta)),vscale(u,alpha))
                if palette(cand)==C:traj.add(cand)
        assert (W,U) in traj
        good=[p for p in traj if p!=(W,U) and poly((W,U),p) in C|{(v,Z,Z) for v in old}]
        assert not good
        counts=Counter(D[i][j] for i,j in combinations(range(11),2));hist=list(counts.values())+list(Counter(poly((W,U),p) for p in base).values())
        assert sum(hist)==66
        report.append(dict(slope_multiplicities=sorted(slopes.values()),trajectories=len(traj),distinct_compatible_companions=len(good),rare=sum(x<=12 for x in hist)))
    print(json.dumps(dict(base=name,exceptional_lines=len(ex),max_bisector_pairs=4,max_collinear=max_collinear,all_old=0,results=report),sort_keys=True))
