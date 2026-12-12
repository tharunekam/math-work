"""Complete integer-root certificate for nearest-band d>=64 SRG parameters."""
import json
from math import isqrt


def coeff(c,mu,m):
    return (4*mu*m-9*(m-1),-4*mu*m-6*(m-1)*(c-mu+m),-(m-1)*c*(c-2*mu+2*m))


def roots(A,B,C):
    if A==0:
        assert B!=0
        return [-C//B] if (-C)%B==0 else []
    delta=B*B-4*A*C
    if delta<0:return []
    s=isqrt(delta)
    if s*s!=delta:return []
    return sorted({(-B+v)//(2*A) for v in (s,-s) if (-B+v)%(2*A)==0})


def run():
    large=[]; profiles=0; finite=[]
    for c in range(-3,1):
        for mu in (1,2):
            for m in range(2,19):
                profiles+=1
                A,B,C=coeff(c,mu,m)
                for d in roots(A,B,C):
                    assert A*d*d+B*d+C==0
                    if d<64:continue
                    assert (3*d+c)%2==0
                    k=(3*d+c)//2;n=d*d-d+1+k
                    assert (k-mu)%m==0
                    r=(k-mu)//m
                    rem=((n-1)*m-k)%(r+m)
                    assert rem!=0
                    large.append(dict(d=d,c=c,mu=mu,m=m,k=k,r=r,multiplicity_remainder=rem))
    for d in range(5,64):
        for eta in (0,1):
            n=d*d+d//2+eta;k=n-1-d*(d-1)
            assert n>2*k+1
            assert (d-1)**2>(n-1)//(d-1)-1+k
            for mu in range(1,k*(k-1)//(d*(d-1))+1):
                num=mu*d*(d-1)
                if num%k:continue
                lam=k-1-num//k
                if not 0<=lam<k:continue
                delta=(lam-mu)**2+4*(k-mu);s=isqrt(delta)
                if s*s!=delta or (s-lam+mu)%2:continue
                r=(s+lam-mu)//2;m=(s-lam+mu)//2
                if m<2 or not 0<r<=d-1:continue
                num=(n-1)*m-k
                if num%(r+m):continue
                f=num//(r+m)
                if 0<f<n-1:finite.append(dict(d=d,eta=eta,k=k,lam=lam,mu=mu,r=r,m=m,f=f))
    assert large==[dict(d=189,c=-3,mu=2,m=8,k=282,r=35,multiplicity_remainder=22),dict(d=118,c=0,mu=2,m=7,k=177,r=25,multiplicity_remainder=8),dict(d=316,c=0,mu=2,m=8,k=474,r=59,multiplicity_remainder=60)]
    assert finite==[dict(d=63,eta=0,k=93,lam=8,mu=2,r=13,m=7,f=1395)]
    return dict(large_polynomial_profiles=profiles,large_roots_rejected_by_multiplicity=large,finite_parameter_survivors=finite)
if __name__=='__main__':print(json.dumps(run(),indent=2,sort_keys=True))
