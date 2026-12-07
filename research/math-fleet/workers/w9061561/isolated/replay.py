"""Reconstruct all surviving norm solutions using only the Python standard library."""
from pathlib import Path
import argparse,gzip,hashlib,itertools,json,math

def trial_prime(n):
    return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))

def primes_from_cert(cert):
    ok={2}
    for n,fac in sorted((int(k),v)for k,v in cert.items()):
        if n==2:
            assert not fac;continue
        assert len({q for q,e,a in fac})==len(fac)
        assert all(q in ok and e>0 and pow(a,n-1,n)==1 and math.gcd(pow(a,(n-1)//q,n)-1,n)==1 for q,e,a in fac)
        assert math.prod(q**e for q,e,a in fac)==n-1
        ok.add(n)
    return ok

def tonelli(n,p):
    if n%p==0:return 0
    if pow(n,(p-1)//2,p)!=1:return None
    q=p-1;s=0
    while q%2==0:q//=2;s+=1
    if s==1:return pow(n,(p+1)//4,p)
    z=2
    while pow(z,(p-1)//2,p)==1:z+=1
    c=pow(z,q,p);t=pow(n,q,p);r=pow(n,(q+1)//2,p)
    while t!=1:
        i=0;u=t
        while u!=1:u=u*u%p;i+=1
        assert 0<i<s
        b=pow(c,1<<(s-i-1),p);r=r*b%p;t=t*b*b%p;c=b*b%p;s=i
    assert r*r%p==n%p
    return r

def square_roots(p,e):
    if p in (5,11):return [0] if e==1 else []
    r=tonelli(110,p)
    if r is None:return []
    h=p
    for _ in range(e-1):
        # One Newton step modulo p*h, with the inverse taken at that full precision.
        r=(r-(r*r-110)*pow(2*r,-1,p*h))%(p*h)
        h*=p
    return [r,(-r)%h]

def twice_dot(a,b):return 2*(a[0]*b[0]+a[1]*b[1])
def norm(a):return a[0]*a[0]+a[1]*a[1]
def rounded(n,d):return (2*n+d)//(2*d)
def reduce2(m,t):
    a=(t,1);b=(m,0)
    while True:
        if norm(a)>norm(b):a,b=b,a
        d=norm(a);d2=twice_dot(a,b)
        if abs(d2)<=d:break
        k=rounded(d2,2*d);b=(b[0]-k*a[0],b[1]-k*a[1])
    if a[0]*b[1]-a[1]*b[0]<0:b=(-b[0],-b[1])
    assert a[0]*b[1]-a[1]*b[0]==m
    return a,b

def ranged(z,coef,lo,hi):
    if coef==0:return None if lo<=z<=hi else (1,0)
    if coef<0:z,coef,lo,hi=-z,-coef,-hi,-lo
    return (-((z-lo)//coef),(hi-z)//coef)

def strip(m,t,xmin,xmax,ymax):
    a,b=reduce2(m,t)
    vals=[a[0]*y-a[1]*x for x in (xmin,xmax)for y in (1,ymax)]
    for j in range(-( -min(vals)//m),max(vals)//m+1):
        bounds=[r for r in (ranged(j*b[0],a[0],xmin,xmax),ranged(j*b[1],a[1],1,ymax))if r is not None]
        for i in range(max(l for l,h in bounds),min(h for l,h in bounds)+1):
            yield i*a[0]+j*b[0],i*a[1]+j*b[1]

def read_layer(row):
    L=row['length'];ten=10**(L-1);ok=primes_from_cert(row['factor_primality'])
    fac={(a,c):f for a,c,f in row['remaining_endpoint_factorizations']};count=0;sol=[]
    for a in range(1,10):
        for c in (0,1,3,5,6,8):
            N=11*(80*a*ten+8*c+1)
            if (a,c)not in fac:
                if ((N//11)%11)in {i*i%11 for i in range(11)}:
                    for p in range(3,1000,2):
                        if not trial_prime(p)or pow(110,(p-1)//2,p)!=p-1:continue
                        u=N;v=0
                        while u%p==0:u//=p;v+=1
                        if v%2:break
                    else:raise ValueError(f'missing original case {(L,a,c)}')
                continue
            pf=fac[a,c];assert all(p in ok and e>=1 for p,e in pf)and math.prod(p**e for p,e in pf)==N
            assert len({p for p,e in pf})==len(pf)
            for gs in itertools.product(*(range(e//2+1)for p,e in pf)):
                g=math.prod(p**j for (p,e),j in zip(pf,gs));m=N//(g*g)
                mods=[(p,e-2*j)for (p,e),j in zip(pf,gs)if e!=2*j]
                for roots in itertools.product(*(square_roots(p,e)for p,e in mods)):
                    parts=[p**e for p,e in mods]
                    t=sum(r*(m//q)*pow(m//q,-1,q)for r,q in zip(roots,parts))%m
                    assert (t*t-110)%m==0
                    xmax=11*math.isqrt(8*(a+1)*ten-7);xmin=11*(1+math.isqrt(8*a*ten))
                    ymax=math.isqrt(max(0,(xmax*xmax-N)//110))
                    for x,y in strip(m,t,-(-xmin//g),xmax//g,ymax//g):
                        if x*x-110*y*y!=m or math.gcd(x,y)!=1:continue
                        x*=g;y*=g
                        if x%22!=11 or y%2==0:continue
                        n=(x//11-1)//2;j=y//2;X=n*(n+1)//2;ds=str(X)
                        if int(ds[-1])!=c:continue
                        count+=1
                        if any(int(b)*int(d)for b,d in zip(ds,ds[1:])):continue
                        D=int(''.join(str(abs(int(b)-int(d)))for b,d in zip(ds,ds[1:]))or 0)
                        assert D==j*(j+1)//2
                        sol.append([n,X,j,D])
    assert sorted(sol)==row['pairs'] and count==row['counts'].get('endpoint_norm_candidates',0)
    return sorted(sol),count

def literal(limit):
    vals=[]
    def rec(word):
        x=int(word);u=math.isqrt(8*x+1)
        if u*u==8*x+1:
            d=int(''.join(str(abs(int(a)-int(b)))for a,b in zip(word,word[1:]))or 0);v=math.isqrt(8*d+1)
            if v*v==8*d+1:vals.append([u//2,x,v//2,d])
        if len(word)<limit:
            for b in ('0123456789'if word[-1]=='0'else '0'):rec(word+b)
    for a in '123456789':rec(a)
    return sorted(vals)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('first',type=int);ap.add_argument('last',type=int);ap.add_argument('directory',type=Path);ap.add_argument('report',type=Path);a=ap.parse_args()
    allsol=[];cs=0;digs={};endpoints=0
    stored=None
    if a.directory.is_file():
        stored=json.loads(gzip.decompress(a.directory.read_bytes()));assert stored['format']==1
    for L in range(a.first,a.last+1):
        if stored:
            payload=dict(stored['layers'][L-1]);payload['factor_primality']=stored['lucas_primality']
            raw=json.dumps(payload,separators=(',',':'),sort_keys=True).encode()+b'\n'
        else:raw=(a.directory/f'{L:03d}.json').read_bytes()
        r=json.loads(raw);assert r['length']==L
        sol,c=read_layer(r);allsol+=sol;cs+=c;digs[L]=hashlib.sha256(raw).hexdigest();endpoints+=len(r['remaining_endpoint_factorizations'])
    if a.first==1 and a.last>=10:assert [x for x in allsol if x[1]<10**10]==literal(10)
    report={'first':a.first,'last':a.last,'confirmed_positive_isolated_pairs':allsol,'endpoint_norm_candidates':cs,'endpoint_cases_total':54*(a.last-a.first+1),'fully_factored_cases':endpoints,'literal_all_isolated_words_through_10_digits':a.first==1 and a.last>=10,'layer_sha256':digs}
    a.report.write_text(json.dumps(report,indent=2)+'\n');print({k:v for k,v in report.items()if k!='layer_sha256'},flush=True)
if __name__=='__main__':main()
