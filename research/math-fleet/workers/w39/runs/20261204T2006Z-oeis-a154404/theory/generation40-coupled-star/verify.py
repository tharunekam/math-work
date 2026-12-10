from math import isqrt, prod

def luc(n):
    a,b=2,1
    for _ in range(n): a,b=b,a+b
    return a

def prime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

assert luc(15)==4*11*31 and prime(11) and prime(31)
factors={7:[29,71,211,911,21211,767131],11:[11,199,331,9901,39161,51164521,1550853481],13:[79,131,521,859,1951,2081,2731,24571,866581,37928281]}
for l,ps in factors.items():
    assert prod(ps)*luc(15)==luc(15*l)
    assert len(set(ps))==len(ps) and all(prime(p) for p in ps)
    h=len(ps)
    assert h < (2 if l==7 else 1)*(l-1)
    print(l,h,l-1,'exact factors')
for l in [17,19,23,29,31]:
    q,r=divmod(luc(15*l),luc(15)); assert r==0
    pprod=1;h=0;k=0
    while pprod<=q:
        k+=1;p=2*l*k+1
        if p%5 in (1,4) and prime(p): pprod*=p;h+=1
    assert h-1<l-1
    print(l,h-1,l-1,'product bound')
assert [l for l in range(7,37) if prime(l)]==list(factors)+[17,19,23,29,31]
L=37;v=L-1;B=4*L*(v//3)
assert 1619**2-1619*1000-1000**2>0
assert B*1000**15*v**2>1619**15*(v+1)**2
print('uniform threshold',L,B)
