"""Sparse generalized-Pell streams from prime-power roots of D modulo divisors of (b−1)^2."""
from functools import cache
from math import isqrt,prod
from pathlib import Path
import json,sys,time
from scan import known
from cf_partial import mods,local
def tonelli(n,p):
 n%=p
 if pow(n,(p-1)//2,p)!=1:return None
 if p%4==3:return pow(n,(p+1)//4,p)
 q=p-1;s=0
 while q%2==0:q//=2;s+=1
 z=2
 while pow(z,(p-1)//2,p)!=p-1:z+=1
 c=pow(z,q,p);x=pow(n,(q+1)//2,p);t=pow(n,q,p);m=s
 while t!=1:
    j=0;a=t
    while a!=1:a=a*a%p;j+=1
    g=pow(c,1<<(m-j-1),p);x=x*g%p;c=g*g%p;t=t*c%p;m=j
 return x
@cache
def local_roots(n,p,e):
 opts=[(1,1,(0,))]
 if n%p==0:return opts
 if p==2:
    roots=(0,);mod=1
    for j in range(1,2*e+1):
        roots=tuple(a for u in roots for a in (u,u+mod) if (a*a-n)%(2*mod)==0);mod*=2
        if not roots:break
        if j%2==0:opts.append((1<<(j//2),mod,roots))
    return opts
 r=tonelli(n,p)
 if r is None:return opts
 inv=pow(2*r,-1,p);mod=p
 for j in range(2,2*e+1):
    r+=((n-r*r)//mod*inv%p)*mod;mod*=p
    if j%2==0:opts.append((p**(j//2),mod,(r,mod-r)))
 return opts
@cache
def invmod(a,b):return pow(a,-1,b)
def streams(D,F):
 data=[(1,1,(0,))]
 for p,e in F.items():
    opts=local_roots(D%(p**(2*e)),p,e);new=[]
    for a,A,ra in data:
        new.append((a,A,ra))
        for b,B,rb in opts[1:]:
            iv=invmod(A%B,B)
            new.append((a*b,A*B,tuple(x+A*((y-x)*iv%B) for x in ra for y in rb)))
    data=new
 return data
def getpts(D,L,F,umax):
 h=isqrt(D);pts=set();terms=0;count=0
 if h*h==D:
    divs=[1]
    for p,e in F.items():divs=[a*p**j for a in divs for j in range(2*e+1)]
    for a in divs:
       b=L*L//a
       if a<b and (a+b)%2==0 and (b-a)%(2*h)==0 and (a+b)//2<=umax:pts.add(((a+b)//2,(b-a)//(2*h)))
    return pts,terms,count
 vmax=isqrt((umax*umax-L*L)//D)
 for S,M,roots in streams(D,F):
    g=L//S;vm=vmax//g;count+=len(roots)
    for z in roots:
        assert z*z%M==D%M
        pp=-z;qq=M;pa,qa,pb,qb=0,1,1,0
        while True:
            a=(pp+h+(qq<0))//qq;p,q=a*pb+pa,a*qb+qa
            if q>vm:break
            u=M*p+z*q
            if 0<u*g<=umax and u*u-D*q*q==M:pts.add((g*u,g*q))
            pp=a*qq-pp;qq=(D-pp*pp)//qq;pa,qa,pb,qb=pb,qb,p,q;terms+=1
 return pts,terms,count
def run(r,exp=120,cap=400000):
 st=time.monotonic();b,c=r['b'],r['c'];L=b-1;F={int(p):e for p,e in r['fully_factored']['L'].items()}
 assert prod(p**e for p,e in F.items())==L;t,s=r['t'],r['s'];xs=known(t,s)
 limit=max(10**exp,max(xs));umax=2*b*limit+b+1;ks=[];cost=0
 for k in r['squareclasses']:
    if not all(local(1%m,b%m,c%m,k%m,m) for m in mods):continue
    D=b*k;h=isqrt(D);ks.append(k)
    if h*h!=D:
        opts=[local_roots(D%(p**(2*e)),p,e) for p,e in F.items()]
        cost+=prod(sum(len(t[2]) for t in oo) for oo in opts)
 out=dict(index=r['index'],t=t,s=s,abc=[1,b,c],upper_bound=str(limit),raw_k_count=r['raw_k_count'],after_projection=len(r['squareclasses']),after_local=len(ks),convergent_streams=cost)
 if cost>cap:
    out.update(status='stream_budget_skip',budget=cap);return out
 details=[];found=set()
 for k in ks:
    pts,nsteps,ns=getpts(b*k,L,F,umax);xset=set()
    for U,V in pts:
       if U<=b+1 or (U-b-1)%(2*b) or V%2:continue
       x=(U-b-1)//(2*b);v=c*x+1
       if v%k or isqrt(v//k)**2!=v//k:continue
       a=(x+1)*(b*x+1)*v;assert isqrt(a)**2==a;xset.add(x)
    found.update(xset);details.append([k,ns,nsteps,len(pts),sorted(xset)])
 assert sum(d[1] for d in details)==cost and set(xs)<=found
 out.update(status='complete',classes=details,pell_solutions=sum(d[3] for d in details),convergent_terms=sum(d[2] for d in details),all_x=sorted(found),square_roots=[str(isqrt((x+1)*(b*x+1)*(c*x+1))) for x in sorted(found)],new=sorted(found-set(xs)),seconds=round(time.monotonic()-st,3))
 return out
if __name__=='__main__':
 here=Path(__file__).resolve().parent;rs=json.loads((here/'preflight.json').read_text())
 for ix in map(int,sys.argv[1:]):
    t=next(r['t'] for r in rs if r['index']==ix);r=json.loads((here/f'projection-{t}.json').read_text())
    if r['status']!='projected':print(ix,'factor gap',r['unverified_cofactors'],flush=True);continue
    o=run(r);(here/f'cf-{t}.json').write_text(json.dumps(o,separators=(',',':'))+'\n');print(ix,t,o['status'],'streams',o['convergent_streams'],'Pell',o.get('pell_solutions'),'new',o.get('new'),'sec',o.get('seconds'),flush=True)
