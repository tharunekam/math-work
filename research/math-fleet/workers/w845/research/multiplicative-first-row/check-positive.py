from pathlib import Path
from math import gcd
here=Path(__file__).resolve().parent
def ghost(a):
    u=[0]
    for n in range(1,len(a)):
        u.append(n*a[n]-sum(a[j]*u[n-j] for j in range(1,n)))
    return u
for name,allowed,depth in [("zero",0,58),("one",1,66),("two",2,70)]:
    lines=(here/(name+".txt")).read_text().splitlines()
    assert lines[0].split()[3:]==[str(depth),"closed"]
    w=[1]+[1 if x=="+" else -1 for x in lines[1]]
    c=[1]+[{"-":-1,"+":1,"0":0}[x] for x in lines[2]]
    assert len(w)==len(c)==depth+1
    odd=[1]+[0]*depth
    for v in range(1,10):
        for i in range(v,depth+1):odd[i]^=odd[i-v]
    assert all(bool(x)==bool(odd[i]) for i,x in enumerate(c))
    a,b=ghost(w),ghost(c)
    assert all(a[i]==b[i] for i in range(1,depth+1) if gcd(i,210)==1)
    failures=[]
    for n in range(2,depth+1):
        p=next(j for j in range(2,n+1) if n%j==0)
        t=n
        while t%p==0:t//=p
        if t!=1 and w[n]!=w[1]*w[n//t]*w[t]:failures.append(n)
    assert len(failures)<=allowed
    print(depth,"exact ghost witness, failed split sites",failures)
