"""Complete isolated-digit triangular-pair census, by square divisors and 2-D lattices."""
import argparse, hashlib, json, math, sys
from collections import Counter
from functools import lru_cache
from pathlib import Path
from sympy import factorint, primerange, sqrt_mod

HERE = Path(__file__).resolve().parent
CANDIDATE_UNITS = sorted({(n*(n+1)//2) % 10 for n in range(20)})
SMALL = list(map(int, primerange(3, 1000)))
INERT = [p for p in SMALL if p not in (5,11) and pow(110, (p-1)//2, p)==p-1]

@lru_cache(None)
def factors(n):
    f={int(p):int(e) for p,e in factorint(n).items()}
    assert n==math.prod(p**e for p,e in f.items())
    return f

proofs={2:[]}
def certify(p):
    if p in proofs:return
    f=factors(p-1)
    for q in f:certify(q)
    witnesses=[]
    for q,e in sorted(f.items()):
        for a in range(2,p):
            if pow(a,p-1,p)==1 and math.gcd(pow(a,(p-1)//q,p)-1,p)==1:break
        else:raise ValueError('failed Lucas–Pocklington criterion')
        witnesses.append([q,e,a])
    proofs[p]=witnesses

def decompositions(items):
    if not items:
        yield 1,{}
        return
    (p,e),*rest=items
    for g,f in decompositions(rest):
        for j in range(e//2+1):
            fe=e-2*j
            yield g*p**j,({**f,p:fe} if fe else dict(f))

def roots(f):
    rs=[0];m=1
    for p,e in sorted(f.items()):
        pe=p**e
        if 110%p==0:
            if e>1:return []
            ys=[0]
        else:
            w=pow(110,(p-1)//2,p)
            if w==p-1:return []
            assert p>2 and w==1
            y=int(sqrt_mod(110,p));t=p
            while t<pe:
                y+=t*(((110-y*y)//t)*pow(2*y,-1,p)%p);t*=p
            ys=sorted({y,(-y)%pe});assert len(ys)==2
        inv=pow(m,-1,pe)
        rs=[r+m*((y-r)*inv%pe) for r in rs for y in ys]
        m*=pe
    assert all((x*x-110)%m==0 for x in rs) and len(set(rs))==len(rs)
    return rs

def dot(x,y):return x[0]*y[0]+x[1]*y[1]
def basis(m,r):
    x,y=(m,0),(r,1)
    while True:
        if dot(y,y)<dot(x,x):x,y=y,x
        v,n=dot(x,y),dot(x,x)
        if 2*abs(v)<=n:break
        k=(2*v+n)//(2*n)
        y=(y[0]-k*x[0],y[1]-k*x[1])
    if x[0]*y[1]-x[1]*y[0]<0:x,y=y,x
    assert x[0]*y[1]-x[1]*y[0]==m
    return x,y

def coeffrange(x,y,m):
    lo=min(0,x)+min(0,y);hi=max(0,x)+max(0,y)
    return range(-((-lo)//m),hi//m+1)

def candidates(m,r,xb,yb):
    x,y=basis(m,r)
    for a in coeffrange(xb*y[1],-yb*y[0],m):
        for b in coeffrange(-xb*x[1],yb*x[0],m):
            X=a*x[0]+b*y[0];Y=a*x[1]+b*y[1]
            if 0<X<=xb and 0<Y<=yb:yield X,Y

def check_length(L):
    stats=Counter(); pairs=[]; metadata=[]
    scale=10**(L-1)
    for a in range(1,10):
        for c in CANDIDATE_UNITS:
            N=11*(8*a*10**L+1+8*c);stats['endpoint_cases']+=1
            Q=1+8*c+8*a*pow(10,L,11)
            if Q%11 not in (0,1,3,4,5,9):
                stats['ramified_mod_11']+=1;continue
            blocked=False
            for p in INERT:
                if N%p:continue
                e=1;t=N//p
                while t%p==0:t//=p;e+=1
                if e%2:
                    blocked=True;stats['odd_inert_prime']+=1;break
            if blocked:continue
            fc=factors(N)
            for p in fc:certify(p)
            metadata.append([a,c,sorted(fc.items())])
            top=11*math.isqrt(8*(a+1)*scale-7)
            bot=11*(math.isqrt(8*a*scale)+1)
            ylim=math.isqrt(max(0,(top*top-N)//110))
            for g,f in decompositions(list(fc.items())):
                m=N//(g*g)
                assert math.prod(p**e for p,e in f.items())==m
                for r in roots(f):
                    stats['lattice_cosets']+=1
                    for x,y in candidates(m,r,top//g,ylim//g):
                        stats['enumerated_positive_points']+=1
                        if x*x-110*y*y!=m or math.gcd(x,y)!=1:continue
                        xx,yy=g*x,g*y
                        if xx<bot or xx%11 or xx%2!=1 or yy%2!=1:continue
                        n=(xx//11-1)//2;j=(yy-1)//2;T=n*(n+1)//2
                        ds=str(T)
                        if len(ds)!=L or int(ds[0])!=a or int(ds[-1])!=c:continue
                        stats['endpoint_norm_candidates']+=1
                        if any(x!='0' and y!='0' for x,y in zip(ds,ds[1:])):continue
                        D=int(''.join(str(abs(int(x)-int(y)))for x,y in zip(ds,ds[1:]))or 0)
                        assert j*(j+1)//2==D
                        pairs.append([n,T,j,D])
    assert len(set(map(tuple,pairs)))==len(pairs)
    return {'length':L,'counts':dict(stats),'pairs':sorted(pairs),'remaining_endpoint_factorizations':metadata}

def verify_lucas(P):
    checked={2}
    assert P.get(2)==[]
    for q,ds in sorted(P.items()):
        if q==2:continue
        assert len({p for p,_,_ in ds})==len(ds) and all(p in checked and e>=1 for p,e,_ in ds)
        assert math.prod(p**e for p,e,_ in ds)==q-1
        for p,_,a in ds:
            assert pow(a,q-1,q)==1 and math.gcd(pow(a,(q-1)//p,q)-1,q)==1
        checked.add(q)
    return len(checked)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('first',type=int);ap.add_argument('last',type=int);ap.add_argument('directory',type=Path);args=ap.parse_args()
    out=args.directory;out.mkdir(parents=True,exist_ok=True)
    for L in range(args.first,args.last+1):
        f=out/f'{L:03d}.json'
        if f.exists():continue
        print('starting',L,flush=True);res=check_length(L);ps=verify_lucas(proofs)
        res['factor_primality']=proofs
        f.write_text(json.dumps(res,separators=(',',':'),sort_keys=True)+'\n')
        print(L,res['counts'],res['pairs'],'prime certificates',ps,flush=True)
if __name__=='__main__':main()
