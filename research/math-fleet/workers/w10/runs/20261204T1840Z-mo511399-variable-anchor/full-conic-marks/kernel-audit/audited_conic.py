"""Complete regular mark census in Q[L,M], 360M²−17L²=7."""
import itertools,json,math,sys
import sympy as s
t=s.symbols('t')
def P(f):return s.Poly(f,t,domain=s.QQ)
def rat_sqrt(q):
    q=s.Rational(q)
    if q<0:return None
    n,d=math.isqrt(int(q.p)),math.isqrt(int(q.q))
    return s.Rational(n,d) if n*n==q.p and d*d==q.q else None
def rank(A,p):
    A=[row[:] for row in A];nr=len(A);nc=len(A[0]);r=0
    for i in range(nc):
        j=next((j for j in range(r,nr) if A[j][i]),None)
        if j is None:continue
        A[r],A[j]=A[j],A[r]; inv=pow(A[r][i],-1,p)
        for j in range(r+1,nr):
            if not A[j][i]:continue
            k=A[j][i]*inv%p
            for l in range(i,nc):A[j][l]=(A[j][l]-k*A[r][l])%p
        r+=1
        if r==nr:break
    return r
def series(a,initial,p=None,n=60):
    f=[initial]
    for j in range(1,n+1):
        q=(a[j] if j<len(a) else 0)-sum(f[i]*f[j-i] for i in range(1,j))
        f.append((q*pow(2*initial,-1,p))%p if p else s.Rational(q,2*initial))
    return f
def matrix(n,k,sg,low,high,p):
    h=2*n-k//2;out=[]
    for i in range(1,2*n):
        row=[]
        for j in range(h+1):
            val=sg*(low[i-j] if i>=j else 0)-(high[j+k//2-i] if j+k//2>=i else 0)
            row.append(int(val%p) if p else val)
        out.append(row)
    return out
def fundamental(D,sg,d,series_data):
    k=D.degree();h=2*d-k//2
    if h<0:return None,'degree'
    p=1_000_000_007
    (lo,hi),(lex,hexact)=series_data
    mat=matrix(d,k,sg,lo,hi,p)
    if rank(mat,p)==h+1:return None,'full-rank-mod-p'
    exact=matrix(d,k,sg,lex,hexact,None)
    ns=s.Matrix(exact).nullspace()
    if not ns:return None,'full-rank-over-Q'
    assert len(ns)==1
    hs=list(ns[0])
    H=P(sum(a*t**j for j,a in enumerate(hs)))
    if not hs[0] or H.degree()!=h:return None,'wrong-poles'
    yc=[sg*sum(hs[j]*lex[i-j] for j in range(min(i,h)+1)) for i in range(2*d)]
    yc.append(hs[-1])
    Y=P(sum(a*t**j for j,a in enumerate(yc)))
    norm=Y**2-D*H**2
    assert norm==P(t**(2*d)).mul_ground(norm.nth(2*d))
    return (Y,H,norm.nth(2*d)),'primitive'
def check_kernel(y,h,D,d,sg,series_data):
    """Check each rational coefficient in BOTH expansions, including endpoints."""
    low,high=series_data[1]
    hd=2*d-D.degree()//2
    assert h.degree()==hd and y.degree()==2*d and h.nth(0)!=0
    for i in range(2*d):
        at_zero=sg*sum(h.nth(j)*low[i-j] for j in range(min(hd,i)+1))
        assert y.nth(i)==at_zero, ('zero expansion',d,sg,i)
    for i in range(1,2*d+1):
        at_infty=sum(h.nth(j)*high[j+D.degree()//2-i]
                     for j in range(max(0,i-D.degree()//2),hd+1))
        assert y.nth(i)==at_infty, ('infinity expansion',d,sg,i)

def multiply(D,unit,U):
    a,b,n=unit;y,h,k=U
    return a*y+D*b*h,a*h+b*y,n*k
def algmul(z,w):
    a,b=z;c,d=w;return a*c+170*b*d,a*d+b*c
def yeval(poly,d,scale,field,L,M):
    # tau is the quadratic unit 17L+6 sqrt(170) M, tau * conjugate = -119.
    base=(17*L,6*M);z=(0,0)
    for a in poly.all_coeffs():
        z=algmul(z,base);z=(z[0]+a,z[1])
    inv=(s.Rational(-17*L,119),s.Rational(6*M,119))
    for _ in range(d):z=algmul(z,inv)
    z=algmul(z,(0,scale) if field else (scale,0))
    assert z[1]==0
    return z[0]
def nonnegative_rational_square(x):return rat_sqrt(x) is not None
def main(allow_reuse=True):
    checks=[]
    alpha=[-49,-7,7,49]; records=[];matches=[]
    samples=[(23,5),(2057,447),(-23,5),(23,-5),(-2057,447),(2057,-447)]
    for size in (2,4):
        for subset in itertools.combinations(alpha,size):
            D=P(s.prod(t*t-34*l*t-119 for l in subset))
            k=D.degree(); coeff=[int(q) for q in D.all_coeffs()]
            p=1_000_000_007;root=119**(size//2)
            data=[]
            for mod in (p,None):
                data.append((series(coeff[::-1],root,mod),series(coeff,1,mod)))
            for sg in (1,-1):
                units={};calls=[];admissible=0
                for d in range(1,k+19):
                    if d%2 and d>1: # An odd pole order cannot give a square.
                        continue
                    parent=next((m for m in units if d%m==0),None) if allow_reuse else None
                    if parent:
                        u=units[parent];z=(P(1),P(0),s.Integer(1))
                        for _ in range(d//parent): z=multiply(D,z,u)
                        kind='power-of-'+str(parent)
                    else:
                        z,kind=fundamental(D,sg,d,data)
                        if z:units[d]=z
                    if z:
                        check_kernel(z[0],z[1],D,d,sg,data)
                        checks.append({'subset':subset,'sign':sg,'d':d,'method':kind,
                                       'matched_rational_coefficients':4*d})
                    if not z or d%2:
                        calls.append([d,kind]);continue
                    y,h,K=z
                    assert y.degree()==2*d and y*y-D*h*h==P(t**(2*d)).mul_ground(K)
                    r=rat_sqrt(K); field=0
                    if r: scale=1/r
                    else:
                        r=rat_sqrt(170*K)
                        if not r:calls.append([d,kind,'nonsquare-leading-class']);continue
                        scale=1/r;field=1
                    if any(y.nth(i)!=(-1 if field else 1)*(-119)**(d-i)*y.nth(2*d-i) for i in range(d+1)):
                        calls.append([d,kind,'not-defined-over-Q']);continue
                    admissible+=2; row=[]
                    for sign in (1,-1):
                        tested=[]
                        for L,M in samples:
                            c=s.Rational(L*L-1,48);yy=yeval(y,d,scale*sign,field,L,M);X=(49*yy-51)/100
                            F=(1+X)*(1+50*X)*(1+c*X)
                            yes=nonnegative_rational_square(F);tested.append([L,M,str(X),yes])
                            if not yes:break
                        if tested[-1][-1]:
                            yr=y.mul_ground(scale*sign)
                            # The only survivors on six sample points must be recognized symbolically.
                            expected=P(((t*t-119)**2-34**2*t*t)*2-48*34**2*51*t*t).mul_ground(s.Rational(1,49*48*34**2))
                            is_regular=(field==0 and d==2 and yr==expected)
                            matches.append({'D':subset,'sg':sg,'d':d,'sign':sign,'regular_X':is_regular,'samples':tested})
                        row.append(tested[-1])
                    calls.append([d,kind,row])
                records.append({'subset':subset,'sqrt_sign_at_zero':sg,'tested':calls,'rational_candidates_with_both_signs':admissible})
    print(json.dumps({'records':records,'surviving':matches,'kernel_checks':checks},indent=2))
if __name__=='__main__':main('--no-reuse' not in sys.argv[1:])
