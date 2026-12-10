"""Independent arithmetic replay of the high-power packet (no imports of verifier)."""
import ast,sys
from pathlib import Path
from fractions import Fraction as R
from math import gcd,isqrt,prod

src=ast.parse(Path(__file__).with_name('verify.py').read_text())
data={n.targets[0].id:ast.literal_eval(n.value) for n in src.body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id in {'CERTS','ROWS'}}
certs,rows=data['CERTS'],data['ROWS']
old={}
for line in Path(sys.argv[1]).read_text().splitlines():
    x=line.split()
    if x and x[0]=='small':old[int(x[1])]=tuple(map(int,x[2:5]))

def is_prime(n):
    if n<2:return False
    if n%2==0:return n==2
    return not any(n%d==0 for d in range(3,isqrt(n)+1,2))

def power(a,b,n):
    r=1
    while b:
        if b%2:r=r*a%n
        a=a*a%n;b//=2
    return r

for p,(a,fs) in certs.items():
    assert all(is_prime(q) for q in fs) and prod(q**e for q,e in fs.items())==p-1
    assert power(a,p-1,p)==1
    for q in fs:assert gcd(power(a,(p-1)//q,p)-1,p)==1

def mm(x,y):
    return (x[0]*y[0]+x[1]*y[2],x[0]*y[1]+x[1]*y[3],x[2]*y[0]+x[3]*y[2],x[2]*y[1]+x[3]*y[3])

def lucas(n):
    x=(1,0,0,1);y=(1,1,1,0)
    while n:
        if n%2:x=mm(x,y)
        y=mm(y,y);n//=2
    return x[0]+x[3]

factors={5:[101,151,12301,18451],7:[65269,620929,8844991,599786069],11:[97420733208491869044199,9439,2435731,363397849,1135879408779734256195614761]}
for ell,ps in factors.items():
    assert len(set(ps))==len(ps) and all(p in certs or is_prime(p) for p in ps)
    assert prod(ps)*lucas(3*ell)==lucas(3*ell**2)

def bounds(q,ell):
    x,y=lucas(q),lucas(q//ell)
    assert lucas(3*q)==x*(x*x+3) and lucas(3*q//ell)==y*(y*y+3)
    return (x,y),(x*x+3,y*y+3)

def bracket(pair,q,step,h,trial):
    candidates=[];k=0
    while len(candidates)<=h:
        k+=1;n=step*q*k+1
        if n%5 in (1,4) and (not trial or is_prime(n)):candidates.append(n)
    x,y=pair
    assert x%y==0 and prod(candidates[:-1])*y<=x<prod(candidates)*y

(a,b),c=bounds(169,13)
assert a==b*596107814364089*671040394220849329
bracket(c,169,6,14,True)
a,b=bounds(2197,13)
bracket(a,2197,2,76,False);bracket(b,2197,6,135,False)

assert sorted(old)==[r[0] for r in rows[:-1]]
new={5:(2,4,19),7:(2,4,41),11:(2,5,136),13:(3,16,211)}
assert all(hs==new.get(ell,old.get(ell)) for ell,hs,_,_ in rows[:-1])
checks=0
for ell,hs,den,nums in rows:
    start=4 if hs is not None else 1
    total=R(0) if hs is None else sum(R(h,ell**j-ell**(j-1)) for j,h in enumerate(hs,1))
    for j,n in enumerate(nums,start):
        q=ell**j;v=(ell-1)*ell**(j-1)
        A=R(n,den);s,t=A.numerator,A.denominator
        c,d=(2,1) if ell==5 else (4,2)
        B=c*q*int(A*v/3)
        assert B>1
        # Equivalent exact comparison, with the base factors assembled separately.
        assert (B**s)*(1000**(3*t))*(v**(d*t)) > (1619**(3*t))*((v+1)**(d*t))
        checks+=1
    total+=R(sum(nums),den)
    assert total<(2 if ell in (5,7) else 1) and start+len(nums)-1>=20
assert 1619*1619>1619*1000+1000*1000
print('PASS: independent matrix, Lucas-prime and exact budget replay;',checks,'budgets')
