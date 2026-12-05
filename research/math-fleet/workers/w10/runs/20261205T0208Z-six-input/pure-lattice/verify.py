"""Independent generic chord-and-tangent and exact finite-integer/shift-certificate replay."""
import gzip,hashlib,json
from fractions import Fraction as Q
from functools import cache
from math import comb,gcd,isqrt,lcm
from pathlib import Path
from sympy.polys.fields import field
from sympy.polys.domains import QQ

p=Path(__file__).resolve().parent
inputs=gzip.decompress((p/'functions.json.gz').read_bytes());rows=json.loads(inputs);bounds={tuple(z['id']):z for z in json.loads((p/'sharp-bounds.json').read_text())}
F,t=field('t',QQ)
def val(co,t):
    n=0
    for a in co:n=n*t+a
    return n

def make_curve(t):
    b=12*t+7;c=12*t*t+19*t+8;L=b*c;M=b+c+L;U=1+b+c
    O=None;P=(0*t,1+0*t);Qp=(4*t+1,4*(2*t+1)*(3*t+1)*(4*t+3))
    roots=[None,(-1+0*t,0*t),(-1/b,0*t),(-1/c,0*t)]
    def add(V,W):
        if V is None:return W
        if W is None:return V
        a,y=V;h,z=W
        if a==h:
            if y==-z:return None
            s=(3*L*a*a+2*M*a+U)/(2*y)
        else:s=(y-z)/(a-h)
        f=(s*s-M)/L-a-h
        return f,s*(a-f)-y
    @cache
    def mx(i,j):
        if (i,j)==(0,0):return O
        if i>0:return add(P,mx(i-1,j))
        if j<0:return add((Qp[0],-Qp[1]),mx(i,j+1))
        return add(Qp,mx(i,j-1))
    return lambda i,j,k:add(mx(i,j),roots[k])

def divrem(N,D):
    a=list(map(Q,N)); b=list(map(Q,D));q=[]
    while len(a)>=len(b):
        c=a[0]/b[0];q.append(c)
        for j in range(len(b)):a[j]-=c*b[j]
        assert a[0]==0;a.pop(0)
    return q or [Q(0)],a or [Q(0)]
def trim(a):
    while len(a)>1 and a[0]==0:a=a[1:]
    return a
def shifted(a,h):
    a=a[::-1]
    return [sum(comb(i,j)*v*h**(i-j) for i,v in enumerate(a) if i>=j) for j in range(len(a))]
def plus(a,b,s):
    l=max(len(a),len(b)); a=[0]*(l-len(a))+a;b=[0]*(l-len(b))+b
    return trim([x+s*y for x,y in zip(a,b)])
generic=make_curve(t)
@cache
def numeric(n):return make_curve(Q(n))
got=set();ints=[];poles=[];snap=[];polys=[];up=0;direct=0
for r in rows:
    N,D=r['numerator'],r['denominator'];i,j,k=key=tuple(r['representatives'][0]);assert len(r['representatives'])==1 and key not in got;got.add(key)
    point=generic(*key)
    assert point is not None and val(D,t)*point[0]==val(N,t)
    q,rem=divrem(N,D)
    if not any(rem):
        assert val(N,t)/val(D,t)==(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)
        polys.append(key);continue
    z=bounds[key];cutoff=z['cutoff']; H=lcm(*(a.denominator for a in q));assert z['grid']==H
    rem=trim(rem); pp=[rem if rem[0]>0 else [-v for v in rem],plus(D,rem,H),plus(D,rem,-H)]
    for poly in pp:
        v=shifted(poly,cutoff);assert v[0]>0 and min(v)>=0
    up=max(up,cutoff)
    for n in range(1,cutoff):
        direct+=1;z=numeric(n)(i,j,k);dd=val(D,n)
        if dd==0:
            assert z is None;poles.append([i,j,k,n]);continue
        x=Q(val(N,n),dd);assert z is not None and x==z[0]
        if x.denominator==1:
            h=int(x);s2=33*n*n+46*n+17;s=isqrt(s2)
            vv=[n,4*n+1,(16*n*n+20*n+5)*(144*n**3+276*n*n+157*n+24)]
            if s*s==s2:vv.extend([(21*n+13+3*s)//2,(21*n+13-3*s)//2])
            ints.append(dict(vector=[i,j,k],t=n,x=h,Pell=s*s==s2,new_positive=h>0 and h not in vv))
        if isqrt(33*n*n+46*n+17)**2==33*n*n+46*n+17:snap.append(n)
assert got=={(i,j,k) for i in range(7) for j in range(-6,7) for k in range(4) if (i or j>0) and 3<=i+abs(j)<=6}
out=dict(generic_ordinary_group_identities=len(got),polynomial_H=polys,proper_functions=len(bounds),
    all_positive_integers_covered=True,sharp_max_cutoff=up,direct_integer_parameter_checks=direct,
    positive_Pell_parameters_below_sharp_cutoffs=sorted(set(snap)),poles=poles,integral_exceptions=ints,
    exact_input_checksum=hashlib.sha256(inputs).hexdigest())
(p/'integer-exceptions.json').write_text(json.dumps(out,indent=2)+'\n')
