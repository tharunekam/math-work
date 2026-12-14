from sympy import isprime, primerange
from math import comb
from collections import Counter
N=[1872655122203229,1939551749493337,1926318518419033,1815780192760975,1809217192205787,1886188125380395,1813649886300055,1815873667522333]
ps=list(primerange(2,4094))
f=[0,1]
while f[-1]<=max(N):f.append(f[-1]+f[-2])
c=[1]
while c[-1]<=max(N):t=len(c);c.append(comb(2*t,t)//(t+1))
for n in N:
    h=Counter(x+y for x in f[2:] for y in c[1:] if x+y+3<=n)
    e=[s for s in h if (n-s)%2 and all((n-s)%p for p in ps if p<=37)]
    l=[s for s in e if all((n-s)%p for p in ps)]
    w=[s for s in l if isprime(n-s)]
    assert sum(h[s] for s in h if (n-s)%2 and isprime(n-s))==sum(h[s] for s in w)
    print(n,len(e),len(l),len(w),sum(h[s] for s in w))
