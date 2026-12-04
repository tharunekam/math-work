"""Direct verification of relative-trace slice kernels, using only binary polynomials."""
def rem(x,y):
    while x and x.bit_length()>=y.bit_length():
        x^=y<<(x.bit_length()-y.bit_length())
    return x
def gcd(x,y):
    while y:x,y=y,rem(x,y)
    return x
def mul(a,b,p):
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
    return rem(z,p)
def power(a,e,p):
    z=1
    while e:
        if e&1:z=mul(z,a,p)
        a=mul(a,a,p);e>>=1
    return z
def irreducible(m):
    for small in range(1,1<<m,2):
        p=(1<<m)|small;t=2
        if any(gcd(power(2,1<<j,p)^2,p)!=1 for j in range(1,m//2+1)):continue
        if power(2,1<<m,p)==rem(2,p):return p
    raise RuntimeError(m)
for m in range(2,23):
    p=irreducible(m);q=1<<m;smap={};ans=None
    for h in range(2,q,2):
        u=mul(h,h,p)^h
        s=1^u^power(u,3,p)
        if not s:continue
        if s not in smap:smap[s]=h;continue
        k=smap[s]
        ker=[0,1,h,h^1,k,k^1,h^k,h^k^1]
        T=1^power(s,q-2,p)
        assert len(set(ker))==8
        assert all((mul(T^1,power(e,8,p),p)^mul(e,e,p)^mul(T,e,p))==0 for e in ker)
        ans=(T,h,k);break
    if m>=7:assert ans
    print(m,p,ans)
