"""Independent arithmetic checks of the signed index-three endpoint and CM reductions."""
from ast import literal_eval
from fractions import Fraction as Q
from math import comb, gcd, isqrt
from pathlib import Path
import json
import sympy as sp

p=Path(__file__).resolve().parents[2]/'search2/last-two-five'
def add(i,j):return (i[0]+j[0],i[1]+j[1])
def scale(c,i):return (min(c*i[0],c*i[1]),max(c*i[0],c*i[1]))
def times(i,j):
    v=[x*y for x in i for y in j];return min(v),max(v)
def zero():return Q(0),Q(0)
def tup(data,den):return tuple(Q(int(z),den) for z in data)
def convolution(a,b):
    z=[Q(0)]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):z[i+j]+=v*w
    return z

def overlap():
    a,b=3,4;x,y=17,18;t=Q(y,x)
    z=5*(a*t**3-b)-8*(a*t-b)/x**2
    assert z==-Q(10668,17**3)
    transcript=(p/'magma43.txt').read_text()
    coords=literal_eval(transcript.split('COORDS ')[1].split('INDEX')[0])
    M=sp.Matrix(coords[:4]);D=sp.Matrix([coords[-1]])-sp.Matrix([coords[11]])
    assert M.det()==3
    n=list(3*D*M.inv());assert all(v.is_Integer for v in n)
    n=list(map(int,n))
    # Independent binomial integration on the actual small segment at the rational point.
    f=[144,192,0,-600,0,192,81]
    assert sum(c*t**j for j,c in enumerate(f))==z*z
    den=10**100
    A=int(sp.integer_nthroot(b*den**5//a,5)[0]);assert a*A**5<b*den**5<a*(A+1)**5
    lo=Q(A,den)-t;hi=lo+Q(1,den);assert 0<lo<hi<1
    coeff=[sum(f[k]*comb(k,j)*t**(k-j) for k in range(j,len(f)))/(z*z) for j in range(len(f))]
    assert coeff[0]==1;coeff[0]=Q(0)
    rho=sum(abs(c)*hi**j for j,c in enumerate(coeff));assert rho<Q(1,20)
    P=[Q(1)];C=Q(1);sum0=sum1=0;N=30
    for nterm in range(N+1):
        av=sum(c*lo**(j+1)/(j+1) for j,c in enumerate(P))
        av1=sum(c*lo**(j+2)/(j+2) for j,c in enumerate(P))
        sum0+=C*av;sum1+=C*(t*av+av1)
        if nterm<N:
            C*=Q(-1-2*nterm,2*nterm+2)
            P=convolution(P,coeff)
    v=[sum0/(-z),sum1/(-z)]
    err=2*hi*rho**(N+1)/((1-rho)*(-z))+2*(hi-lo)
    assert err<Q(1,10**45)
    data=json.loads((p/'r43/periods512.json').read_text());den=10**data['denominator_power_of_ten']
    logs=[[tup(i,den) for i in row] for row in data['two_point_logs_rows']]
    Pinv=[[tup(i,den) for i in row] for row in data['inverse_real_period_matrix']]
    PP=[[tup(i,den) for i in row] for row in data['real_period_columns']]
    rem=[]
    for j in range(2):
        term=add(scale(6,(v[j]-err,v[j]+err)),scale(3,logs[-1][j]))
        for i,k in enumerate(n):term=add(term,scale(-k,logs[i][j]))
        rem.append(term)
    m=[]
    for i in range(2):
        lo,hi=add(times(Pinv[i][0],rem[0]),times(Pinv[i][1],rem[1]))
        k=-((-lo.numerator)//lo.denominator)
        assert lo<=k<=hi and hi-lo<Q(1,10**42)
        m.append(k)
    for j in range(2):
        lv=(Q(0),Q(0))
        for k,row in zip(n,logs[:4]):lv=add(lv,scale(k,row[j]))
        lv=add(lv,scale(-3,logs[-1][j]))
        for i,k in enumerate(m):lv=add(lv,scale(k,PP[j][i]))
        assert lv[0]>0 and max(lv[0],6*(v[j]-err))<=min(lv[1],6*(v[j]+err))
    un=list(map(int,3*sp.Matrix([coords[-1]])*M.inv()))
    assert un==[4,2,2,0] and gcd(*un,3)==1
    brel=[]
    for i in range(2):
        w=zero()
        for j in range(2):
            h=scale(3,logs[4][j])
            for k,row in zip(un,logs[:4]):h=add(h,scale(-k,row[j]))
            w=add(w,times(Pinv[i][j],h))
        lo,hi=w;mk=-((-lo.numerator)//lo.denominator)
        assert lo<=mk<=hi and hi-lo<Q(1,10**505)
        brel.append(mk)
    return dict(opposite_infinity_times_three_in_controls=un,opposite_infinity_periods=brel,signed_ordinate=str(z),control_coefficients=n,period_coefficients=m,
                short_integral_radius_lt_inverse_power10=45,gcd_of_full_row=gcd(*n,3,*m))

def cm_case(q):
    f=lambda x:81*x**6+192*x**5-600*x**3+192*x+144
    char=lambda c:0 if c%q==0 else 1 if pow(c%q,(q-1)//2,q)==1 else -1
    n1=q+2+sum(char(f(x)) for x in range(q))
    nn=next(j for j in range(2,q) if char(j)==-1)
    # F_(q²) via z²=nn. Norm sign gives its quadratic character.
    def mul(P,Q):
        u,v=P;r,s=Q
        return ((u*r+nn*v*s)%q,(u*s+r*v)%q)
    n2=q*q+2
    for u in range(q):
        for v in range(q):
            a,b=0,0
            for c in [81,192,0,-600,0,192,144]:
                a,b=mul((a,b),(u,v));a=(a+c)%q
            n2+=char(a*a-nn*b*b)
    a=q+1-n1;b=(n2-q*q-1+a*a)//2
    x=sp.symbols('x');poly=sp.Poly(x**4-a*x**3+b*x*x-q*a*x+q*q,x)
    assert poly.is_irreducible and b%q
    u=a*a-4*(b-2*q);v=(b+2*q)**2-4*q*a*a
    assert all(isqrt(h)**2!=h for h in [u,v,u*v])
    return dict(p=q,counts=[n1,n2],frobenius_pair=[a,b],real_discriminant=u,radicand_norm=v)
rows=[cm_case(q) for q in [19,29]]
assert isqrt(rows[0]['real_discriminant']*rows[1]['real_discriminant'])**2!=rows[0]['real_discriminant']*rows[1]['real_discriminant']
print(json.dumps(dict(overlap=overlap(),cm=rows),indent=2))
