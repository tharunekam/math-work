import math, json

def factor(n):
    f={}; p=2
    while p*p<=n:
        while n%p==0:
            f[p]=f.get(p,0)+1; n//=p
        p+=1 if p==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f

def tau(n): return math.prod(e+1 for e in factor(n).values())
def inert(n): return math.prod(p**e for p,e in factor(n).items() if p%4==3)

cases=nonprimitive=degenerate=stronger=0
for D in range(1,81):
    for x in range(2,34,2):
        for b in range(1,24,2):
            g=math.gcd(x//2,b); u=x//2//g; v=b//g
            U=u*u+(u-v)**2; V=u*u+(u+v)**2
            a=factor(D).get(2,0); C=inert(D)*inert(g)**4
            m=D*(x**4+4*b**4)
            assert m==4*D*g**4*U*V and math.gcd(C,U*V)==1
            assert U%2==V%2==1 and 1<=U<V
            z=2 if U==1 else 4
            assert (U==1)==(u==v==1)
            lower=z*(a+3)*tau(C)
            assert tau(m)>=lower
            cases+=1; nonprimitive+=g>1; degenerate+=U==1
            stronger+=U>1 and tau(C)>1
assert tau(1620)==30<60
L=6126120; phi=1105920; D=67; a=6; j=20; b0=5031; R=5234881; p=11361001
H=200*L*phi
assert factor(D)=={D:1} and factor(p)=={p:1} and p%L==R and math.gcd(R,L)==1
assert math.prod([4,6,4,6,10,12,16])==phi
for h in [0,1,2,7,101]:
    b=b0+H*h; k=4*D*b**4+j; e,rem=divmod(k+2-50,200)
    assert b%2==1 and e>0 and rem==0 and 50*(4*e+1)==k+2
    assert (D*pow(2,24,L)*pow(R,4*e,L)+k)%L==0
    assert k>j and 12<=j+2<24
    if h==0: seed=dict(b=b,e=str(e),k=str(k),prime=p,residue=R,period=str(H))
print(json.dumps(dict(cases=cases,nonprimitive=nonprimitive,degenerate=degenerate,stronger=stronger,seed=seed,period_checks=5,lower=24,budget=22),separators=(',',':')))
