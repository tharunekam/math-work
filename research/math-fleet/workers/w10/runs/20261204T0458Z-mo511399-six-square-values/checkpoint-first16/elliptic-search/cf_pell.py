"""All bounded positive solutions of U²-DV²=N by nearest convergent denominators, with exact integers."""
from functools import cache
from math import gcd,isqrt
from pathlib import Path
from sympy import divisors
from fixed_pell import k_classes,possible
import json,sys,time

def bounded(D,N,Umax):
    if D<1 or N<1:raise ValueError('positive D,N needed')
    h=isqrt(D);points=set()
    if h*h==D:
        for a in divisors(N):
            b=N//a
            if a>=b or (a+b)%2 or (b-a)%(2*h):continue
            u=(a+b)//2;v=(b-a)//(2*h)
            if u<=Umax:points.add((int(u),int(v)))
        return points
    if Umax*Umax<=N:return points
    vmax=isqrt((Umax*Umax-N)//D)
    # p/q and pp/qq are consecutive convergents, including the initial 1/0.
    m=0;den=1;cf=h
    pp,qq,p,q=1,0,h,1
    S=1+N//(2*h)
    while q<=vmax:
        m=den*cf-m;den=(D-m*m)//den;cf=(h+m)//den
        pn,qn=cf*p+pp,cf*q+qq
        A=p*p-D*q*q;B=p*pp-D*q*qq
        if q<qn:
            for sabs in range(S+1):
                disc=D*sabs*sabs+A*N
                if disc<0:continue
                root=isqrt(disc)
                if root*root!=disc:continue
                for s in ((sabs,-sabs) if sabs else (0,)):
                    for value in ((root,-root) if root else (0,)):
                        num=value-B*s
                        if num%A:continue
                        r=num//A;v=r*q+s*qq;u=r*p+s*pp
                        if q<=v<qn and 0<u<=Umax:
                            assert u*u-D*v*v==N
                            points.add((u,v))
        pp,qq,p,q=p,q,pn,qn
    return points

def scan(a,b,c,xmax,maxcomplex=None):
    N=(b-a)**2;umax=2*a*b*xmax+a+b
    ks=k_classes(a,b,c)
    allowed=[k for k in ks if possible(a,b,c,k)]
    budget=sum(1+N//(2*isqrt(a*b*k)) for k in allowed)
    if maxcomplex is not None and budget>maxcomplex:
        return {'triple':[a,b,c],'status':'budget_skipped','total_cf_inner_bound':budget}
    hits=set();stats=[]
    for k in allowed:
        pts=bounded(a*b*k,N,umax)
        found=set()
        for u,v in pts:
            if u<=a+b or (u-a-b)%(2*a*b) or v%2:continue
            x=(u-a-b)//(2*a*b)
            cx=c*x+1
            if cx%k or isqrt(cx//k)**2!=cx//k:continue
            z=(a*x+1)*(b*x+1)*cx;assert isqrt(z)**2==z;found.add(x)
        hits.update(found)
        stats.append({'k':k,'pell_solution_count':len(pts),'positive_inputs':sorted(found)})
    return {'triple':[a,b,c],'status':'exhausted_to_bound','xmax':str(xmax),'all_squareclasses':len(ks),'survive_local_filters':len(allowed),'total_cf_inner_bound':budget,'classes':stats,'all_positive_inputs':sorted(hits)}

def test():
    for D in range(1,160):
        for N in (1,4,9,16,25,36,49,64,100,144,225):
            ulimit=700
            cmp={(isqrt(D*v*v+N),v) for v in range(1,1+isqrt((ulimit*ulimit-N)//D))
                 if isqrt(D*v*v+N)**2==D*v*v+N}
            assert bounded(D,N,ulimit)==cmp,(D,N,cmp^bounded(D,N,ulimit))
    print('Exhaustive brute crosscheck: 1749 D,N pairs, U≤700, perfect correspondence.',flush=True)

if __name__=='__main__':
    if sys.argv[1]=='test':test();sys.exit()
    rows=[];exp=int(sys.argv[2]);budget=int(sys.argv[3]);seen=set()
    for line in Path(sys.argv[1]).read_text().splitlines():
        a,b,c=map(int,line.split()[:3])
        if (a,b,c) in seen:continue
        seen.add((a,b,c));r=scan(a,b,c,10**exp,budget)
        rows.append(r);print((a,b,c),r['status'],r.get('all_positive_inputs'),r['total_cf_inner_bound'],flush=True)
        Path(sys.argv[4]).write_text(json.dumps(rows,separators=(',',':'))+'\n')
