import math,itertools,sys,json,gzip,csv,hashlib
from fractions import Fraction as F
from pathlib import Path
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent/'isogeny-transport'))
from transport import square,size,classify,orbit,pool,digest
from sympy import primerange
SMALL_PRIMES=list(primerange(2,20000))
def formula(v):
    w=2*(v*v-1)/(7*(v*v+1));h=w*w
    A=-2*(-169-12020*h+678000*h**2-12680000*h**3+80000000*h**4)
    z=(100*h-1);e=20*h-1;f=1+80*h;g=400*h-31;k=500*h-41;ell=9-200*h+2000*h*h
    B=z*z*e*f*g*k*ell
    s=square(A*A-4*B)
    assert s is not None
    roots=sorted([F(0),(-A+s)/2,(-A-s)/2]);assert len(set(roots))==3
    xs=[z*z*f*k/9,z*f*g*k/9,f*(300*h-11)**2*k/49,f*g*ell,9*z*e*k,-9*z*z*e*k]
    pts=[]
    for x in xs:
        y=square(x*(x*x+A*x+B))
        assert y is not None,(v,w,x,'not on curve')
        pts.append((x,y))
    assert len(set(xs))==6
    return w,roots,pts

def jinv(roots):
    lo,mid,hi=roots;u=(mid-lo)/(hi-lo)
    return 256*(u*u-u+1)**3/((u*u)*(1-u)**2)
def small_bad(j):
    den=j.denominator;r=1;pr=[]
    for p in SMALL_PRIMES:
        if den%p==0:
            pr.append(p);r*=p
            if r>=500000:break
    return pr
def root_width(rs):
    a,b,c=rs
    return ((b-a)/(c-a)).denominator
def rubinstein_js():
    out=set();rows=0
    for path in sorted((D.parent/'independent-route').glob('rubinstein-*.tsv.gz')):
        with gzip.open(path,'rt') as f:
            for i in csv.DictReader(f,delimiter='\t'):
                A,b,c,d,e=json.loads(i['a_invs']);b2=A*A+4*b;b4=A*c+2*d;b6=c*c+4*e;b8=(b2*b6-b4*b4)//4
                delta=-b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
                out.add(F((b2*b2-24*b4)**3,delta));rows+=1
    return out,rows
def compute(M=10):
    rub,nrub=rubinstein_js();seeds=[];seen=set();old_elkies=set()
    for t in range(2,9):
        a=(8*t-1)*(32*t+7);b=8*(t+1)*(15*t-8)*(31*t-7)
        old_elkies.add(jinv(sorted(map(F,[0,a*a-16*b,a*a]))))
    for n in range(2,M+1):
        for d in range(1,n):
            if math.gcd(n,d)!=1:continue
            v=F(n,d);w,rs,gens=formula(v);j=jinv(rs)
            if j in seen:continue
            seen.add(j);bad=small_bad(j)
            assert j not in rub and j not in old_elkies
            seeds.append(dict(v=str(v),w=str(w),roots=list(map(str,rs)),j=str(j),bad=bad,lb=math.prod(bad),
                 primitive_root_spread=root_width(rs),generators=[[str(x),str(y)] for x,y in gens]))
    return nrub,seeds
if __name__=='__main__':
    n,rows=compute();print(n,len(rows))
    for row in sorted(rows,key=lambda x:x['primitive_root_spread'])[:12]:print(row['v'],row['w'],row['primitive_root_spread'],row['lb'])
