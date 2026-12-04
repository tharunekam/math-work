"""Independent stdlib checks of the finite data in the endomorphism note."""
from pathlib import Path
from math import isqrt
import hashlib, json, sys

def trim(a,p):
    a=[v%p for v in a]
    while a and a[-1]==0:a.pop()
    return a
def rem(a,b,p):
    a=trim(a,p);b=trim(b,p)
    while len(a)>=len(b):
        k=len(a)-len(b);v=a[-1]*pow(b[-1],-1,p)%p
        for j,c in enumerate(b):a[k+j]=(a[k+j]-v*c)%p
        a=trim(a,p)
    return a
def mul(a,b,p):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
    return trim(c,p)
def power(a,n,f,p):
    r=[1]
    while n:
        if n&1:r=rem(mul(r,a,p),f,p)
        a=rem(mul(a,a,p),f,p);n//=2
    return r
def gcd_degree(a,b,p):
    while b:a,b=b,rem(a,b,p)
    return len(trim(a,p))-1
def prime(p):return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def coeff(a,b):return [9*b*b,16*a*b,0,-50*a*b,0,16*a*b,9*a*a]
def cycles(f,p):
    assert prime(p) and f[-1]%p
    assert gcd_degree(f,[i*f[i] for i in range(1,len(f))],p)==0
    x=[0,1];counts={}
    for d in range(1,7):
        x=power(x,p,f,p)
        y=x+[0]*max(0,2-len(x));y[1]-=1
        n=gcd_degree(f,trim(y,p),p)
        n-=sum(e*c for e,c in counts.items() if d%e==0)
        assert n>=0 and n%d==0
        counts[d]=n//d
    return [d for d,c in counts.items() for _ in range(c)]
def eval1(f,x,p):
    v=0
    for c in reversed(f):v=(v*x+c)%p
    return v
def point_counts(f,p):
    assert prime(p)
    squares={i*i%p for i in range(p)}
    nonres=next(i for i in range(2,p) if i not in squares)
    def mult(x,y):return ((x[0]*y[0]+nonres*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
    square2={mult((a,b),(a,b)) for a in range(p) for b in range(p)}
    assert f[-1]%p in squares and f[-1]%p!=0
    n1=2+sum(1 if (v:=eval1(f,x,p))==0 else 2 if v in squares else 0 for x in range(p))
    n2=2
    for a in range(p):
        for b in range(p):
            v=(0,0)
            for c in reversed(f):
                v=mult(v,(a,b));v=((v[0]+c)%p,v[1])
            n2+=1 if v==(0,0) else 2 if v in square2 else 0
    return n1,n2
def nonsquare(n):return n>0 and isqrt(n)**2!=n

source=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parents[1]/'general/endomorphism_check.json'
data=json.loads(source.read_text())
assert {(w['a'],w['b']) for w in data['symmetric_galois']}=={(1,2),(1,3),(1,4),(1,6),(1,12),(2,3)}
for w in data['symmetric_galois']:
    f=coeff(w['a'],w['b']);out=[cycles(f,p) for p in w['primes']]
    assert out==w['types'] and out[0]==[6] and out[1]==[1,5]
    assert out[2] in ([1,2,3],[1,1,1,1,2])
for w in data['ordinary_reductions']:
    p=w['p'];f=coeff(3,4);assert len(cycles(f,p))>0
    n1,n2=point_counts(f,p)
    a1=p+1-n1;twice_a2=n2-p*p-1+a1*a1;assert twice_a2%2==0
    a2=twice_a2//2
    delta=a1*a1-4*a2+8*p;norm=(a2+2*p)**2-4*p*a1*a1
    assert (n1,n2,a1,a2,delta,norm)==tuple(w[k] for k in ('N1','N2','a1','a2','delta','norm'))
    assert a2%p!=0 and all(nonsquare(t) for t in (delta,norm,delta*norm))
assert [w['p'] for w in data['ordinary_reductions']]==[19,29]
assert nonsquare(data['ordinary_reductions'][0]['delta']*data['ordinary_reductions'][1]['delta'])
out={'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'verifier_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'galois_cases':6,'ordinary_reductions':2,'point_count_method':'direct square tables over Fp and Fp2','all_checks_passed':True}
print(json.dumps(out,indent=2))
