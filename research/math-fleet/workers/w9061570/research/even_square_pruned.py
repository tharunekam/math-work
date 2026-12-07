"""Exact terminal-square search with attained prefix-gain pruning."""
from argparse import ArgumentParser
from fractions import Fraction
from math import gcd,isqrt
from pathlib import Path
import json
from terminal_singleton_bound import primes
from powerful_width import is_prime

def width(n):return 10**len(str(n))
S=(2,3,7,11,13,17,19,23,29,31)
def search(lo,hi):
    bins=[(max(lo,10**(d-1)),min(hi,10**d-1),10**d)for d in range(len(str(lo)),len(str(hi))+1)]
    bound=min(Fraction(a*a,10*w)for a,b,w in bins)
    
    pre=[]
    # Each remaining optional small prime has gain at most max(1,10D(p)/p^2).
    cap=[Fraction(1)]*(len(S)+1)
    for i in reversed(range(len(S))):
        p=S[i];cap[i]=cap[i+1]*max(Fraction(1),Fraction(10*width(p),p*p))
    def left(i,n,c):
        if (c+1)*cap[i].numerator*bound.denominator<=n*cap[i].denominator*bound.numerator:return
        if i==len(S):
            if n%2==0:pre.append((Fraction(c+1,n),n,c))
            return
        p=S[i];left(i+1,n,c);z=n*p
        for e in range(2,100):
            z*=p;k=width(e);C=(c*width(p)+p)*k+e
            if e>=10 and (C+1)*cap[i+1].numerator*bound.denominator<=z*cap[i+1].denominator*bound.numerator:break
            left(i+1,z,C)
    left(0,1,0)
    pre.sort()
    if not pre:
        return dict(bounds=[lo,hi],prefixes=0,optional_primes=0,suffixes=0,
                    discriminants=0,square_discriminants=0,integer_terminal_solutions=0,fixed_points=[])
    maximum_gain=pre[-1][0]
    budget=maximum_gain/bound
    limit=min(hi,100*budget.numerator//budget.denominator)
    opts=[]
    for p in primes(limit):
        if p<37:continue
        Rat=Fraction(p*p,10*width(p))
        if Rat<budget:opts.append((Rat,p))
    opts.sort()
    factors=[(p,p*p,10*width(p))for v,p in opts]
    raw=[(c+1,f,c)for v,f,c in pre]
    suffix=[];tot=[0]*4;hits=[];pruned=0
    terminal_bounds={}
    for maximum in [max(S)]+[p for p,_,_ in factors]:
        allowed=[Fraction(max(a,maximum+1)**2,10*D)
                 for a,b,D in bins if max(a,maximum+1)<=b]
        terminal_bounds[maximum]=min(allowed) if allowed else None
    def visit(start,P,Q):
        nonlocal pruned
        maximum=max((p for p,e in suffix),default=max(S))
        terminal_bound=terminal_bounds[maximum]
        if (terminal_bound is None or
                P*terminal_bound.numerator*maximum_gain.denominator >=
                Q*terminal_bound.denominator*maximum_gain.numerator):
            pruned+=1
            return
        tot[0]+=1
        preprod=1;code=0;place=1
        for p,e in sorted(suffix):
            k=width(p)*width(e);preprod*=p**e;place*=k;code=code*k+p*width(e)+e
        m=maximum
        for a,b,D in bins:
            low=max(a,m+1)
            if low>b:continue
            A=P*low*low;B=Q*10*D
            lower=0;upper=len(raw)
            while lower<upper:
                mid=(lower+upper)//2
                u,v,_=raw[mid]
                if u*B<=v*A:lower=mid+1
                else:upper=mid
            for k in range(lower,len(raw)):
                _,f,c=raw[k];F=f*preprod;C=c*place+code
                T=25+F*(10*D*C+2);tot[1]+=1
                r=isqrt(T)
                if r*r!=T:continue
                tot[2]+=1
                if (r+5)%F:continue
                q=(r+5)//F
                if low<=q<=b:
                    assert F*q*q==10*D*C+10*q+2
                    tot[3]+=1
                    if is_prime(q):hits.append([F,C,q])
        for i in range(start,len(factors)):
            p,x,y=factors[i];num=P*x;den=Q*y
            if num*budget.denominator>=den*budget.numerator:break
            for e in range(2,100):
                den_e=den*(width(e)//10)
                if num*budget.denominator>=den_e*budget.numerator:break
                suffix.append((p,e));visit(i+1,num,den_e);suffix.pop();num*=p
    visit(0,1,1)
    return dict(bounds=[lo,hi],prefixes=len(raw),maximum_prefix_gain=str(maximum_gain),optional_primes=len(factors),pruned_suffix_branches=pruned,suffixes=tot[0],discriminants=tot[1],square_discriminants=tot[2],integer_terminal_solutions=tot[3],fixed_points=hits)
if __name__=='__main__':
    ap=ArgumentParser();ap.add_argument('lo',type=int);ap.add_argument('hi',type=int);ap.add_argument('out');a=ap.parse_args()
    result=search(a.lo,a.hi);Path(a.out).write_text(json.dumps(result,indent=2)+'\n');print(result)
