"""Select a low-term binary irreducible modulus by Rabin's criterion."""
def factors(n):
    return [p for p in range(2,n+1) if n%p==0 and all(p%i for i in range(2,int(p**.5)+1))]
def rem(a,b):
    while a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a
def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return a
def irred(n,low):
    f=(1<<n)|low
    qs={n//p for p in factors(n)}
    x=2
    for i in range(1,n+1):
        x=rem(sum(1<<(2*j) for j in range(n) if x>>j&1),f)
        if i in qs and gcd(x^2,f)!=1:return False
    return x==2
if __name__=='__main__':
    for m in range(1,58,2):
        n=2*m
        low=next(v for v in range(3,10000,2) if v.bit_count()%2==0 and irred(n,v))
        print(m,low,flush=True)
