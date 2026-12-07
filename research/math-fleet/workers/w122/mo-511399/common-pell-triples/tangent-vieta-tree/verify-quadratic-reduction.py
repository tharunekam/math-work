"""Independent complete residue check for quadratic base changes at 17."""
from collections import Counter

P = 17

def trim(f):
    while f and f[-1] == 0:
        f.pop()
    return f

def add(f,g):
    out=[0]*max(len(f),len(g))
    for i,a in enumerate(f):
        out[i]+=a
    for i,a in enumerate(g):
        out[i]+=a
    return trim([a%P for a in out])

def multiply(f,g):
    if not f or not g:
        return []
    out=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            out[i+j]=(out[i+j]+a*b)%P
    return trim(out)

def remainder(f,g):
    f=f[:]
    inverse=pow(g[-1],P-2,P)
    while len(f)>=len(g):
        shift=len(f)-len(g)
        coefficient=f[-1]*inverse%P
        for i,b in enumerate(g):
            f[i+shift]=(f[i+shift]-coefficient*b)%P
        trim(f)
    return f

def gcd(f,g):
    while g:
        f,g=g,remainder(f,g)
    if not f:
        return []
    inverse=pow(f[-1],P-2,P)
    return [a*inverse%P for a in f]

def derivative(f):
    return trim([i*f[i]%P for i in range(1,len(f))])

def squarefree_degree(f):
    result=0
    sign=1
    while len(f)>1:
        common=gcd(f,derivative(f))
        result+=sign*(len(f)-len(common))
        sign=-sign
        f=common
    return result

def target(a,b,c,d,e):
    u=[b,0,a]
    x=[e,d,c]
    A=add(x,[1])
    B=add(add(multiply(u,x),x),[1])
    C=add(multiply(multiply(u,u),x),[1])
    return multiply(multiply(A,B),C)

assert squarefree_degree(target(1,7,1,0,5))==0
assert squarefree_degree(multiply([1,0,1],multiply([1,1,0,1],[1,1,0,1])))==2
histogram=Counter()
for a in range(1,P):
    for c in range(1,P):
        for b in range(P):
            for e in range(P):
                degree=squarefree_degree(target(a,b,c,1,e))
                histogram[degree]+=1
                assert degree>2,(a,b,c,1,e,degree)
assert sum(histogram.values())==(P-1)**2*P**2
assert dict(histogram)=={4:18,6:241,8:2618,10:18569,12:52538}
print("Verified all",sum(histogram.values()),"normalized residue tuples at17.")
print("Squarefree-degree histogram",dict(sorted(histogram.items())))
