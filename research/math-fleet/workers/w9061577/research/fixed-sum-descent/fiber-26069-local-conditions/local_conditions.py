"""Necessary local conditions on all signed target coordinates, on both root charts."""
import json, math
from functools import reduce
from pathlib import Path
N=210768
J=26069
T=6*J
def val(n,p,k):
    if n==0:return k
    v=0
    while v<k and n%p==0:v+=1;n//=p
    return v
def square(n,p,k):
    v=val(n,p,k)
    if v==k:return True
    if v%2:return False
    u=n//p**v
    if p==2:return u%2**min(3,k-v)==1
    return pow(u%p,(p-1)//2,p)==1
def poly(coeff,x,m):
    z=0
    for a in reversed(coeff):z=(z*x+a)%m
    return z
def check(F,A,D,x,p,k):
    m=p**k
    if not square(poly(F,x,m),p,k):return False
    a=poly(A,x,m);d=poly(D,x,m); v=val(d,p,k)
    if a%p**v:return False
    if v==k:return True
    prec=k-v; mod=p**prec
    z=(a//p**v*pow(d//p**v,-1,mod))%mod
    if p==2 and z%2==0:return False
    b=(N-2*J**3+2*J-z**3+z)%mod
    t=val(T,p,prec)
    if b%p**t:return False
    if t==prec:return True
    q=prec-t;mod2=p**q
    r2=b//p**t*pow(T//p**t,-1,mod2)%mod2
    if p==2 and r2%2:return False
    return square(r2,p,q)
def run(row,p,depth):
    i,F,G,B=row
    h=reduce(math.gcd,G+[T*B*a for a in F])
    D=[T*B*a//h for a in F];A=[-g//h for g in G]
    charts=[(F,A,D),(F[::-1],A[::-1],D[::-1])]
    survivors=[list(range(p)),[0]]
    counts=[]
    for k in range(1,depth+1):
        if k>1:
            prev=p**(k-1)
            survivors=[[x+t*prev for x in xs for t in range(p)] for xs in survivors]
        survivors=[[x for x in xs if check(*c,x,p,k)] for c,xs in zip(charts,survivors)]
        counts.append([len(xs) for xs in survivors])
        if not any(survivors):break
    return counts
def main():
    maps=json.loads(Path('maps.json').read_text())
    assert len(maps)==7 and [r[0] for r in maps]==list(range(1,8))
    results={str(p):{str(r[0]):run(r,p,k) for r in maps} for p,k in [(2,12),(3,7),(131,2),(199,2)]}
    Path('result.json').write_text(json.dumps(results,indent=2)+'\n')
    for p,by in results.items():
        print('p',p,'locally surviving classes',[i for i,rows in by.items() if sum(rows[-1])])
        print('final chart counts',[(i,rows[-1]) for i,rows in by.items()])
    print('COMPLETE all seven signed nonneutral classes in both primitive local charts')
if __name__=='__main__':main()
