from argparse import ArgumentParser
from math import gcd,isqrt,prod
from collections import defaultdict
import json

def norm_three(d,largest):
    root=isqrt(d)
    assert root*root<d
    max_z=isqrt((largest*largest-3)//d)
    for residue in range(3):
        if (residue*residue-d)%3:continue
        p0,q0=-residue,3
        h0,h1,k0,k1=0,1,1,0
        while True:
            term=(p0+root+int(q0<0))//q0
            h,k=term*h1+h0,term*k1+k0
            if k>max_z:break
            T=3*h+residue*k
            yield T,k
            p0=term*q0-p0
            q0=(d-p0*p0)//q0
            h0,h1,k0,k1=h1,h,k1,k

def family(max_n,digits):
    models=defaultdict(set);steps=0;raw=0
    for n in range(3,max_n+1):
        for a in [1,2,4,8]:
            numerators=[n*(n-2),n*n-4,n*(n+2)]
            if any(v%a for v in numerators):continue
            u,v,w=[x//a for x in numerators]
            K=n*v;D=n*n-3
            for T,z in norm_three(D,n+K*10**digits):
                steps+=1
                if T<=n or (T-n)%K or T*T-D*z*z!=3:continue
                b=(T-n)//K
                c=K*K*b**3+3*n*K*b*b+(3*n*n-3)*b+a
                if len({a,b,c})<3:continue
                h=(T*T+n*T+n*n-4)//a
                ys=[(n-1)*(1+b*u)*(T-1),D*z*(1+b*v),(n+1)*(1+b*w)*(T+1),(1+a*h)*(1+b*h)]
                xs=[u,v,w,h]
                assert all(y*y==prod(1+q*x for q in (a,b,c)) for x,y in zip(xs,ys))
                g=gcd(gcd(a,b),c);model=tuple(sorted(q//g for q in (a,b,c)))
                models[model].update(g*x for x in xs)
                raw+=1
    return models,steps,raw

if __name__=='__main__':
    p=ArgumentParser();p.add_argument('--n',type=int,default=2048);p.add_argument('--digits',type=int,default=150)
    p.add_argument('--output');args=p.parse_args()
    models,steps,raw=family(args.n,args.digits)
    print(len(models),'primitive models,',raw,'source tuples,',steps,'convergents')
    if args.output:
        with open(args.output,'w')as f:
            for abc,xs in sorted(models.items()):
                print(*abc,len(xs),*sorted(xs),file=f)
