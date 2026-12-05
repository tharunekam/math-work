from math import prod,isqrt
from pathlib import Path
import json,sys
from collections import Counter
def solve(rows):
    hist=Counter();found={}
    for line in rows:
        u,v,w,a,b=map(int,line.split());xs=u,v,w
        S=sum(xs);T=u*v+v*w+w*u;R=u*v*w
        D=16*a*b*prod(1+a*z for z in xs)*prod(1+b*z for z in xs)
        d=isqrt(D)
        if d*d!=D:hist['false_positive_hash']+=1;continue
        hist['exact_discriminants']+=1
        L=1-a*b*T;K=a+b+a*b*S
        q2=L*L-4*K*a*b*R
        q1=2*(a+b)*L-4*(K+(a*b)**2*R)
        q0=(a-b)**2
        assert q1*q1-4*q0*q2==D
        if q2:roots={(t-q1)//(2*q2) for t in (-d,d) if (t-q1)%(2*q2)==0}
        elif q1 and q0%q1==0:roots={-q0//q1}
        else:roots=set()
        for c in sorted(roots):
            if c<=b:continue
            hist['admissible_integer_coefficients']+=1
            A=a*b*c;B=a*b+a*c+b*c;C=a+b+c
            m=isqrt(B+A*S);n=-isqrt(1+A*R)
            if m*m!=B+A*S or n*n!=1+A*R:continue
            if 2*m*n!=C-A*T:n=-n
            assert 2*m*n==C-A*T
            assert all((m*x+n)**2==(1+a*x)*(1+b*x)*(1+c*x) for x in xs)
            found.setdefault((a,b,c),[]).append([list(xs),[m,n]])
    return hist,found
if __name__=='__main__':
    with open(sys.argv[1]) as stream:hist,found=solve(stream)
    print(json.dumps({'counters':hist,'models':[[abc,rows] for abc,rows in sorted(found.items())]},indent=2))
