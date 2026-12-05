"""Independent unshifted group, root-neighborhood certificate, alternative Pell enumeration."""
import gzip,hashlib,json,math,sys
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sympy as S
from sympy.polys.fields import field
from sympy.polys.domains import QQ
sys.set_int_max_str_digits(0)
root=Path(__file__).resolve().parent
F,v=field('v',QQ);H=v*v-33
t=4+(310-54*v)/H;s=27+v*(t-4)
def group(t,s):
    b,c=12*t+7,12*t*t+19*t+8
    lead=b*c;quad=b+c+lead;lin=1+b+c
    gs=[(0*t,1+0*t),(4*t+1,4*(2*t+1)*(3*t+1)*(4*t+3)),
        ((21*t+13+3*s)/2,(972*t**3+2043*t*t+1458*t+351+(180*t*t+249*t+87)*s)/2)]
    T=[None,(-1+0*t,0*t),(-1/b,0*t),(-1/c,0*t)]
    for x,y in gs: assert y*y==(x+1)*(b*x+1)*(c*x+1)
    def add(A,B):
        if A is None:return B
        if B is None:return A
        x,y=A;u,w=B
        if x==u:
            if y==-w:return None
            slope=(3*lead*x*x+2*quad*x+lin)/(2*y)
        else:slope=(w-y)/(u-x)
        xx=(slope*slope-quad)/lead-x-u
        return xx,slope*(x-xx)-y
    @cache
    def mul(i,n):
        if n<0:
            x,y=mul(i,-n);return x,-y
        if n==0:return None
        return add(mul(i,n-1),gs[i])
    @cache
    def base(m,n,k):return add(mul(2,k),add(mul(1,n),mul(0,m)))
    def result(m,n,k,j):
        P=add(base(m,n,k),T[j]);return None if P is None else P[0]
    return result
generic=group(t,s)
@cache
def numeric(a,b):return group(Q(a),Q(b))
def horner(co,x):
    val=0
    for n in co:val=val*x+n
    return val
def asinteger(poly):
    den=math.lcm(*(n.denominator for n in poly.values()))
    a=[int(poly.get((i,),0)*den) for i in range(poly.degree(),-1,-1)]
    d=math.gcd(*a)
    return [v//d for v in a]
def sign_interval(poly,mid,den):
    # Taylor expansion of den^n P((mid+z)/den); |z|<=2. No floating point.
    coeff=[];sden=1
    for a in poly:
        b=[0]*(len(coeff)+1)
        for i,x in enumerate(coeff):b[i]+=mid*x;b[i+1]+=x
        b[0]+=a*sden
        sden*=den;coeff=b
    if abs(coeff[0])<=sum(abs(v)<<i for i,v in enumerate(coeff[1:],1)):return 0
    return 1 if coeff[0]>0 else -1

def alternate_pell(bound):
    # Use the square of the generating unit. y=33t+23; y²-33s²=-32.
    res={}
    for b in range(1,1042):
        n=33*b*b-32;a=math.isqrt(n)
        if a*a!=n or a%33!=23:continue
        while a<=33*bound+23:
            if a>23:res[(a-23)//33]=b
            a,b=1057*a+6072*b,184*a+1057*b
    return sorted(res.items())
@cache
def pell(B):return alternate_pell(B)
def check(fpath):
    z=json.loads(gzip.decompress(fpath.read_bytes()));vec=z['vector']
    f=horner(z['num'],v)/horner(z['den'],v); assert f==generic(*vec)
    C=z['tail'];M=C['H'];poly=F.zero
    for j,x,y in C['terms']:
        a,b=Q(x),Q(y);assert (a*M).denominator==(b*M).denominator==1
        poly+=F(a.numerator)/a.denominator*t**j+F(b.numerator)/b.denominator*s*t**(j-1)
    w=M*(f-poly)
    g=C['equation'];power=len(g)-1
    assert power in [1,2] and all(type(a)==int for a in g)
    if power==2:
        disc=g[1]**2-4*g[0]*g[2]
        assert disc<0 or math.isqrt(disc)**2!=disc
    N,D=w.numer,w.denom
    E=sum((N**(power-i)*D**i)*a for i,a in enumerate(g))
    assert E and not E.rem(H.numer)
    masks=[asinteger(D**power-E),asinteger(D**power+E)]
    if power==1:
        n=E
        while not n.rem(H.numer):n=n.exquo(H.numer)
        masks.append(asinteger(n))
    assert all(masks)
    near=[]
    for sg in [1,-1]:
        bits=2
        while True:
            den=1<<bits;mid=math.isqrt(33*den*den)*sg
            signs=[sign_interval(m,mid,den) for m in masks]
            if all(signs) and signs[0]==signs[1]:break
            bits=bits*2
            if bits>2048:raise AssertionError(('unexpected isolation',vec,sg))
        # |v−sg*sqrt(33)|<149/(t−4), and interval includes a radius 1/den around root.
        B=max(60,4+149*den);pairs=pell(B);out=[];poles=[]
        for tt,ss in pairs:
            ss*=sg
            x=numeric(tt,ss)(*vec)
            if x is None:poles.append(tt)
            elif x.denominator==1:out.append([str(tt),str(ss),str(x.numerator)])
        assert not out and not poles,(vec,sg,out,poles)
        near.append(dict(sign_s=sg,bits=bits,mid=str(mid),cutoff=str(B),interval_polynomial_signs=signs,ordinary_group_checks=len(pairs)))
    return dict(vector=vec,coordinate_sha256=hashlib.sha256((str(z['num'])+'/'+str(z['den'])).encode()).hexdigest(),neighborhoods=near)

def main():
    files=sorted((root/'charts').glob('*.gz'));assert len(files)==164
    records=[check(f) for f in files]
    assert len({r['coordinate_sha256'] for r in records})==164
    expected={(m,n,k,j) for k in range(1,6) for m in range(-4,5) for n in range(-4,5) for j in range(4) if abs(m)+abs(n)+k==5}
    assert expected=={tuple(z['vector']) for z in records}
    (root/'replay.json.gz').write_bytes(gzip.compress((json.dumps(records,separators=(',',':'))+'\n').encode(),mtime=0))
    print(json.dumps(dict(sections=len(files),all_normalized_functions_distinct=True,all_generic_functions_independently_match=True,all_local_sign_certificates=True,
    ordinary_signed_group_checks=sum(j['ordinary_group_checks'] for r in records for j in r['neighborhoods']),
    max_cutoff=max(int(j['cutoff']) for r in records for j in r['neighborhoods']),
    cutoffs_in_bits=sorted({j['bits'] for r in records for j in r['neighborhoods']}),poles=[],integral=[],unresolved=[]),indent=2))
if __name__=='__main__':main()
