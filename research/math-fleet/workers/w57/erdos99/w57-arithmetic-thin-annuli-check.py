import hashlib, json, math, platform, random, itertools
from pathlib import Path
from fractions import Fraction as F
rng=random.Random(991258)

def Q(a,b): return a*a+a*b+b*b

def det3(x,y,z):
    return x[0]*(y[1]*z[2]-y[2]*z[1])-x[1]*(y[0]*z[2]-y[2]*z[0])+x[2]*(y[0]*z[1]-y[1]*z[0])

def ceildiv(x,y): return -((-x)//y)

def annulus(cx,cy,D,e):
    # Independent integer enumeration in rows; all squared distances are exact.
    q=math.lcm(cx.denominator,cy.denominator,e.denominator)
    x,y=int(q*cx),int(q*cy)
    lo,hi=4*int(q*(D-e))**2,4*int(q*(D+e))**2
    bound=math.isqrt(hi//3)
    out=set()
    for b in range(ceildiv(y-bound,q),(y+bound)//q+1):
        t=q*b-y
        h=hi-3*t*t
        if h<0: continue
        u=math.isqrt(h)
        l=max(0,lo-3*t*t); v=math.isqrt(l)
        if v*v<l: v+=1
        for left,right in [(-u,-v),(v,u)]:
            for a in range(ceildiv(left-t+2*x,2*q),(right-t+2*x)//(2*q)+1):
                assert (D-e)**2<=Q(F(a)-cx,F(b)-cy)<=(D+e)**2
                out.add((a,b))
    return sorted(out)

def center_shell(p0,p1,p2):
    a,b=p1[0]-p0[0],p1[1]-p0[1]; c,d=p2[0]-p0[0],p2[1]-p0[1]
    den=3*(a*d-b*c)
    if not den: return None
    x=F(Q(a,b)*(c+2*d)-Q(c,d)*(a+2*b),den)
    y=F((2*a+b)*Q(c,d)-(2*c+d)*Q(a,b),den)
    q=abs(den); X,Y=q*x,q*y
    assert X.denominator==Y.denominator==1
    M=Q(X,Y)
    assert M.denominator==1 and M>0
    for p in [p0,p1,p2]:
        assert Q(q*(p[0]-p0[0])-X,q*(p[1]-p0[1])-Y)==M
    return q,X,Y,M

scalar=0
for _ in range(3000):
    D=rng.randrange(160,10**7); e=F(rng.randrange(0,1001),100000*D)
    # Use integer L<=min(D,(1000 e)^(-1/3)); exact bound suffices.
    L=D
    if e:
        L=1; hi=D
        while L<hi:
            mid=(L+hi+1)//2
            if 1000*e*mid**3<=1: L=mid
            else: hi=mid-1
    assert L>=1 and 1000*e*L**3<=1
    bound=6*(L+2*e)*(F(L*L,2*D)+2*e)*(4*D*e)
    assert bound<=24*e*L**3+96*D*e*e*L
    assert bound*bound<F(3,4)
    scalar+=1
triples=0
for _ in range(3000):
    ps=[(rng.randint(-100,100),rng.randint(-100,100)) for j in range(3)]
    result=center_shell(*ps)
    if result:
        D=200; q,X,Y,M=result
        assert M<=10000*D**6
        triples+=1
counts={}; N=10000
for a in range(-116,117):
    for b in range(-116,117):
        n=Q(a,b)
        if 1<=n<=N: counts[n]=counts.get(n,0)+1
for n in range(1,N+1):
    tau=sum(1+(d*d!=n) for d in range(1,math.isqrt(n)+1) if n%d==0)
    assert counts.get(n,0)<=6*tau
cases=labels=clusters=quadruple_checks=0
for i in range(300):
    D=rng.randrange(160,701)
    q=rng.randrange(1,13)
    cx,cy=F(rng.randrange(-20,21),q),F(rng.randrange(-20,21),q)
    e=F(0) if i%4==0 else F(1,100*D**(i%4))
    ps=annulus(cx,cy,D,e)
    # Exact angular test: cluster lies within +/- L/(2D) radians of anchor.
    L=D
    if e:
        while 1000*e*L**3>1: L-=1
    for p0 in ps:
        A,B=2*(p0[0]-cx)+(p0[1]-cy),p0[1]-cy
        rows=[]; points=[]
        for p in ps:
            X,Y=2*(p[0]-cx)+(p[1]-cy),p[1]-cy
            dot=A*X+3*B*Y; cross=A*Y-B*X
            if dot>0 and 3*cross*cross*(2*D)**2<=L*L*dot*dot:
                points.append(p)
                rows.append((p[0]-p0[0],p[1]-p0[1],Q(*p)-Q(*p0)))
        for x,y,z in itertools.combinations(rows,3):
            assert det3(x,y,z)==0
            quadruple_checks+=1
        clusters+=1
    cases+=1; labels+=len(ps)
# Nontrivial lifted determinant test: exact norm shells with many points.
rich_clusters=rich_checks=0
for D in [182,217,247,273,301,364,399,511,637,651]:
    ps=annulus(F(0),F(0),D,F(0))
    p0=ps[0]
    rows=[(p[0]-p0[0],p[1]-p0[1],Q(*p)-Q(*p0)) for p in ps]
    for x,y,z in itertools.combinations(rows,3):
        assert det3(x,y,z)==0
        rich_checks+=1
    rich_clusters+=1
print(json.dumps({'python':platform.python_version(),'seed':991258,'scalar_cases':scalar,'noncollinear_center_shell_cases':triples,'norm_values_checked':N,'shifted_annuli':cases,'enumerated_labels':labels,'angular_clusters':clusters,'cluster_determinants':quadruple_checks,'rich_shells':rich_clusters,'rich_shell_determinants':rich_checks,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'exit':0,'scope':'exact arithmetic regression; not proof of asymptotic estimate or optimizer search'},indent=2))
