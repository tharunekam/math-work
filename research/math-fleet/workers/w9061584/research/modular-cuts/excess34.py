"""Prove absence of an uncovered excess-34 support, with an exact finite exponent check."""
from fractions import Fraction
from math import gcd, prod
from four_excesses import profiles


def sigma_pow(p,a):
    return (p**(a+1)-1)//(p-1)


def permitted_exponents(fixed,group):
    P=[3]+sorted(group)
    limit=10**21
    F={3,*fixed}
    lower=[3]+[2 if p%3==2 else 1 for p in P[1:]]
    tail=[1]*(len(P)+1)
    for i in reversed(range(len(P))):
        tail[i]=tail[i+1]*P[i]**lower[i]
    found=[]
    def visit(i,n,s,f,fs,a):
        if i==len(P):
            if s>2*n and s%3==34%3 and 34%gcd(f,fs)==0:
                found.append(tuple(a))
            return
        p=P[i]
        x=lower[i]
        while n*p**x*tail[i+1]<limit:
            if p%3==1 and (x+1)%3==0:
                x+=1
                continue
            # For q≡2 (mod 3) we require an even exponent because 3∤34.
            if p%3==2 and x%2==1:
                x+=1
                continue
            val=p**x
            sig=sigma_pow(p,x)
            visit(i+1,n*val,s*sig,f*(val if p in F else 1),
                  fs*(sig if p in F else 1),a+[x])
            x+=1
    visit(0,1,1,1,1,[])
    return P,found


def main():
    survivors=[]
    for fixed,j,minimum,cap,group in profiles(34):
        P,rows=permitted_exponents(fixed,group)
        for a in rows:
            survivors.append((fixed,j,P,a))
    [(fixed,j,P,a)]=survivors
    assert fixed==(13,19,23) and j==2
    assert P==[3,13,19,23,37,41,43,47,61,67]
    assert a==(4,1,1,2,1,2,1,2,1,1)
    # A possible support prime 37 would have exponent one. Its sigma is
    # 38, a multiple of the known divisor 19 of n; but 19 does not divide 34.
    assert 38%19==0 and 34%19!=0
    # Replace the four unknown 1 mod 3 primes by 43,61,67,73, the first
    # four above 34 after excluding 37. The two 2 mod 3 primes start at 41,47.
    new=[3,13,19,23,43,41,61,47,67,73]
    n=prod(p**x for p,x in zip(new,a,strict=True))
    s=prod(sigma_pow(p,x) for p,x in zip(new,a,strict=True))
    assert (s,n)==(1000162041229722595840,504193249688043710691)
    assert s<2*n
    print("Unique profile before the 19-divisibility constraint",fixed,j,a)
    print("Upper bound on actual abundancy",Fraction(s,n),"< 2")


if __name__=="__main__":
    main()
