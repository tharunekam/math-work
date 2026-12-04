"""Invert two singleton squares at once on each fixed signed anchor shape."""
from itertools import combinations,product
from math import gcd,isqrt,prod
import json,sys
from sympy import divisors,sqrt_mod
from follow import factors, root_count
from inverse_equal import crt


def configurations(H):
    moduli=(16,9,25,49,11,13,17,19,23,29,31,37,41,43,64,81,121,169)
    square={m:{q*q%m for q in range(m)} for m in moduli}
    for M in (1,2):
        K=[v for v in range(-H,H+1) if v and (M==1 or v%2)]
        for k in combinations(K,3):
            x=[(sum(k)-r)//M for r in k]
            if min(x)<1 or gcd(*k)!=1:
                continue
            Q=(0,1)
            for r in k:
                Q=crt(*Q,(M*r)%(r*r),r*r)
                if Q is None:
                    break
            if Q is None:
                continue
            t,L=Q
            minimum=max(M*r+r*r for r in k)
            t+=max(0,(minimum-t+L-1)//L)*L
            offset=[1+s*((t-M*r)//(r*r)) for s,r in zip(x,k)]
            slopes=[s*(L//(r*r)) for s,r in zip(x,k)]
            local=next((m for m in moduli if not any(all((b+a*n)%m in square[m]
                       for a,b in zip(slopes,offset)) for n in range(m))),None)
            yield dict(M=M,k=k,x=x,D0=t,L=L,slopes=slopes,offset=offset,obstruction=local)


def squarepart(n):
    f=factors(n)
    return prod(p for p,e in f.items() if e%2),prod(p**(e//2) for p,e in f.items())


def options(A,B):
    plans=[]
    for i,j in combinations(range(3),2):
        p,q=A[i],A[j]
        g=gcd(p,q)
        p//=g;q//=g
        h=q*B[i]-p*B[j]
        if not h:
            continue
        if h<0:
            i,j=j,i;p,q=q,p;h=-h
        pf,ps=squarepart(p);qf,qs=squarepart(q)
        D=pf*qf;N=qf*h
        fs=factors(N)
        score=prod(sum(root_count(D,f,z) if z else 1
                       for z in range(e%2,e+1,2)) for f,e in fs.items())
        plans.append((score,i,j,D,N,qf*qs,ps,fs))
    return sorted(plans,key=lambda x:x[0])


def solve_norm(D,N,limit,fs):
    u0=isqrt(D)
    if u0*u0==D:
        for f in divisors(N):
            f=int(f);e=N//f
            if e>f and (f+e)%2==0 and (e-f)%(2*u0)==0 and (f+e)//2<=limit:
                yield (f+e)//2,(e-f)//(2*u0)
        return
    if limit*limit<=N:
        return
    vmax=isqrt((limit*limit-N)//D)
    for exponents in product(*(range(e//2+1) for e in fs.values())):
        g=prod(p**e for p,e in zip(fs,exponents))
        m=N//(g*g);vm=vmax//g
        if not vm:
            continue
        for z in ([0] if m==1 else sqrt_mod(D,m,all_roots=True)):
            z=int(z)
            P,Q=-z,m
            pn,pm,qn,qm=0,1,1,0
            while True:
                a=(P+u0+(Q<0))//Q
                p,q=a*pm+pn,a*qm+qn
                if q>vm:
                    break
                u=m*p+z*q
                if 0<u*g<=limit and u*u-D*q*q==m:
                    yield g*u,g*q
                P=a*Q-P
                assert (D-P*P)%Q==0
                Q=(D-P*P)//Q
                pn,pm,qn,qm=pm,p,qm,q


def run(H,bound,cap):
    out=[]
    for row in configurations(H):
        if row['obstruction']:
            out.append(row)
            continue
        a,b=row['slopes'],row['offset']
        nmax=(bound-row['D0'])//row['L']
        plans=options(a,b)
        if not plans or plans[0][0]>cap:
            row['status']='budget_or_proportional_skip';out.append(row);continue
        score,i,j,D,N,u,v,fs=plans[0]
        limit=u*isqrt(a[i]*nmax+b[i])
        results={};records=0
        for U,V in solve_norm(D,N,limit,fs):
            records+=1
            if U%u or V%v:
                continue
            n,r=divmod((U//u)**2-b[i],a[i])
            if r or not 0<=n<=nmax:
                continue
            assert (V//v)**2==a[j]*n+b[j]
            if not all(isqrt(t*n+s)**2==t*n+s for t,s in zip(a,b)):
                continue
            d=row['D0']+n*row['L'];M=row['M'];k=row['k']
            abc=[(d-M*r)//(r*r) for r in k]
            xs=sorted(set(row['x']+[4*d//(M*M)]))
            if len(set(abc))<3 or len(xs)<4:
                continue
            ys=[isqrt(prod(1+a*t for a in abc)) for t in xs]
            assert all(y*y==prod(1+a*t for a in abc) for t,y in zip(xs,ys))
            results[d]=dict(abc=abc,x=xs,y=ys)
        row.update(status='complete',estimatedStreams=score,D=D,N=N,normRecords=records,hits=results)
        out.append(row)
    return dict(H=H,anchorParameterInclusive=str(bound),cap=cap,shapes=out)


if __name__=='__main__':
    print(json.dumps(run(int(sys.argv[1]),10**int(sys.argv[2]),int(sys.argv[3]))))
