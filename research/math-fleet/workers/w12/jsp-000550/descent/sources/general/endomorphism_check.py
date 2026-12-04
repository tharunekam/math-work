"""Verify Galois-cycle and ordinary-reduction endomorphism certificates."""
from math import isqrt, gcd
from pathlib import Path
import json
from jacobian_rank_lower import coeff,power,gcd_degree,ev
from verify_jacobian_rank_lower import good

WITNESSES={(1,2):(7,13,71),(1,3):(7,11,23),(1,4):(7,11,37),
           (1,6):(11,13,131),(1,12):(7,23,97),(2,3):(7,11,59)}


def cycles(f,p):
    assert good(f,p)
    counts={}
    for j in range(1,7):
        result=power(f,[0,1],p**j,p)+[0,0];result[1]-=1
        value=gcd_degree(f,result,p)-sum(i*v for i,v in counts.items() if j%i==0)
        assert value>=0 and value%j==0
        counts[j]=value//j
    out=[d for d in counts for _ in range(counts[d])]
    assert sum(out)==6
    return out


def frobenius(f,p):
    assert good(f,p)
    squares={z*z%p for z in range(p)}
    char=lambda x:0 if x%p==0 else 1 if x%p in squares else -1
    nonsquare=next(t for t in range(2,p) if char(t)<0)
    n1=p+2+sum(char(ev(f,x,p)) for x in range(p));n2=p*p+2
    assert char(f[-1])==1
    for u in range(p):
        for v in range(p):
            x=y=0
            for z in reversed(f):
                x,y=(u*x+nonsquare*v*y+z)%p,(u*y+v*x)%p
            n2+=char(x*x-nonsquare*y*y)
    a1=p+1-n1
    assert (n2-1-p*p+a1*a1)%2==0
    a2=(n2-1-p*p+a1*a1)//2
    delta=a1*a1-4*(a2-2*p)
    norm=(a2+2*p)**2-4*p*a1*a1
    assert a2%p and all(x>0 and isqrt(x)**2!=x for x in (delta,norm,delta*norm))
    return dict(p=p,N1=n1,N2=n2,a1=a1,a2=a2,delta=delta,norm=norm)


def main():
    samples=[]
    for (a,b),ps in WITNESSES.items():
        f=coeff(a,b)
        types=[cycles(f,p) for p in ps]
        assert types[0]==[6] and types[1]==[1,5] and types[2] in ([1,2,3],[1,1,1,1,2])
        samples.append(dict(a=a,b=b,primes=ps,types=types))
    special=[frobenius(coeff(3,4),p) for p in (19,29)]
    assert isqrt(special[0]['delta']*special[1]['delta'])**2!=special[0]['delta']*special[1]['delta']
    for t in range(7):
        f=coeff(3,4)
        A=27*t**3+32*t*t-56*t-4;B=20*t*t-8*t-16
        assert 9*sum(v*t**j for j,v in enumerate(f))==A*A+5*B*B
    out=dict(symmetric_galois=samples,special_ratio='4/3',ordinary_reductions=special)
    print(out)
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')


if __name__=='__main__':main()
