"""Joint coefficient lifts of the positive 40 and 48 square anchors."""
import math,itertools,json,sys
from pathlib import Path
from sympy import factorint, primerange
from sympy.solvers.diophantine.diophantine import diop_DN
def squarefree(x):return math.prod(int(p) for p,e in factorint(x).items() if e%2)
def pair_lifts(x,y,source,cap):
    x,y=sorted((x,y))
    k,l=[squarefree(1+s*source) for s in (x,y)]
    raw=x*y*k*l;D=squarefree(raw);m=math.isqrt(raw//D)
    assert D>1
    N=y*k*(y-x); e,f=map(int,diop_DN(D,1)[0]);assert e*e-D*f*f==1
    bmax=math.isqrt(N*(e-1)//(2*D))
    amax=y*k*math.isqrt((1+x*cap)//k)
    seeds=[];lifts=set();ns=0
    # Modular prefilter on B uses only the necessary square condition on A.
    mod=8*9*5*7
    squares={a*a%mod for a in range(mod)}
    bs=[b for b in range(mod) if (N+D*b*b)%mod in squares]
    for b0res in bs:
        lo=-bmax+((b0res+bmax)%mod)
        for b0 in range(lo,bmax+1,mod):
            raw=N+D*b0*b0;a0=math.isqrt(raw)
            if a0*a0!=raw:continue
            seeds.append((a0,b0));A,B=a0,b0
            while B<0 or A<=amax:
                ns+=1
                if B>=0 and A%(y*k)==0 and B%m==0:
                    U=A//(y*k);V=B//m;d,rem=divmod(k*U*U-1,x)
                    if not rem and 1<=d<=cap:
                        assert 1+y*d==l*V*V
                        lifts.add(d)
                A,B=e*A+D*f*B,f*A+e*B
    assert source in lifts
    return sorted(lifts),{'source':source,'k':k,'l':l,'D':D,'m':m,'N':N,'unit':[e,f],'Bmax':bmax,'representatives':sorted(seeds),'visited':ns,'count':len(lifts)}
def mask(t,ps):
    neg=zero=0
    for i,p in enumerate(ps):
        r=pow(t%p,(p-1)//2,p)
        if r==0:zero|=1<<i
        elif r!=1:neg|=1<<i
    return neg,zero
def search(abc,anchor,other,remaining,cap):
    mods=list(primerange(3,180))
    pools=[]; rec=[]
    for d in abc:
        ds,detail=pair_lifts(anchor,other,d,cap);rec.append(detail)
        pools.append([(v,1+v*remaining,*mask(1+v*remaining,mods)) for v in ds])
    ret=[];ns=nss=0
    for (i,f,ni,zi),(j,g,nj,zj) in itertools.product(*pools[:2]):
        if i==j: continue
        n,z=ni^nj,zi|zj
        for k,h,nk,zk in pools[2]:
            ns+=1
            if (n^nk)&~(z|zk):continue
            nss+=1
            if k in (i,j):continue
            p=f*g*h;root=math.isqrt(p)
            if root*root!=p:continue
            vals=sorted([i,j,k]);marks=sorted([anchor,other,remaining]); ys=[]
            for q in marks:
                prod=math.prod(1+v*q for v in vals);y=math.isqrt(prod);assert y*y==prod;ys.append(y)
            ret.append({'abc':vals,'marks':marks,'ordinates':ys})
    return {'original':abc,'anchor':anchor,'other':other,'remaining':remaining,'cap':str(cap),'pools':rec,'joint_triples':ns,'after_moduli':nss,'hits':ret}
def main():
    rows=[]
    cap=10**100
    for abc,X,p,q in [([3,38,245],40,3,458),([1,11,50],48,7,34)]:
        for u,v in [(p,q),(q,p)]:
            rows.append(search(abc,X,u,v,cap))
    print(json.dumps(rows,indent=2))
if __name__=='__main__':main()
