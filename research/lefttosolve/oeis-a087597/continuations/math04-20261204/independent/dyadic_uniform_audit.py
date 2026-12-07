from math import isqrt
def row(k):
    terms={}
    for i in range(k+1):
        for j in range(k+1):
            e=2**i+2**j; terms[e]=terms.get(e,0)+2
        e=2**i;terms[e]=terms.get(e,0)+3
    r=0;items=[]
    for e,a in sorted(terms.items(),reverse=True):
        w,r=divmod(r+a,9)
        if not items: q=0
        else:q=10*w+abs(a-10*w)
        items.append((e,q))
    assert r==0
    return items
def factors(n):
    fac=[]
    for d in range(2,isqrt(n)+1):
        if n%d==0:
            fac.append(d)
            while n%d==0:n//=d
    if n!=1:fac.append(n)
    return fac
for u,(p,order) in enumerate(((17,272),(647,417962),(359,64261))):
    assert all(p%d for d in range(2,isqrt(p)+1))
    c=4*(42*u*u+99*u+63)+5;b=4*(252*u+301);a=1512
    delta=b*b-4*a*c
    print(p,'delta',delta,'v1',delta//p%p,'Leg',pow(5*a,(p-1)//2,p),'factor/order/residue',[(q,pow(10,order//q,p*p)) for q in factors(order)],'orderfull',pow(10,order,p*p))
for k in range(2,292,3):
    h,u=divmod(k//3,3)
    expected=378*h*h+(252*u+301)*h+42*u*u+99*u+63
    assert sum(q for e,q in row(k))==expected
for k in (2,5,8):
    for L in (2,3,6):
        X=10**L; F=sum(X**(2**i) for i in range(k+1));m=(2*F**2+3*F)//9
        d=str(m);n=int(''.join(str(abs(int(x)-int(y))) for x,y in zip(d,d[1:])))
        assert 10*n==sum(q*X**e for e,q in row(k))
print('97 row totals, 9 direct decimal evaluations')
