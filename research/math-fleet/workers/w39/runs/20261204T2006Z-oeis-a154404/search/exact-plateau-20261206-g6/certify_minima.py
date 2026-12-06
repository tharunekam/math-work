"""Create explicit certificates for the four exact minima; SymPy is generator only."""
import json, math
from pathlib import Path
from sympy import factorint, primerange, isprime
BASES=(2,3,5,7,11,13,17,19,23,29,31,37)
small=list(map(int,primerange(2,500)))
nodes={}
def lucas(p):
    if p==2: return
    if str(p) in nodes:return
    fs={int(q):int(e) for q,e in factorint(p-1).items()}
    assert math.prod(q**e for q,e in fs.items())==p-1
    for q in fs:lucas(q)
    a=2
    while not(pow(a,p-1,p)==1 and all(math.gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in fs)):
        a+=1
        assert a<p
    nodes[str(p)]={'a':a,'factors':sorted(fs.items())}
def mr_composite(p,a):
    d=p-1;k=0
    while d%2==0:d//=2;k+=1
    x=pow(a,d,p)
    if x in (1,p-1):return False
    for _ in range(k-1):
        x=x*x%p
        if x==p-1:return False
    return True
cases=[]
for line in Path('minima.tsv').read_text().splitlines():
    n,ct,idx=map(int,line.split());f=[0,1]
    while f[-1]<=n:f.append(f[-2]+f[-1])
    c=[1];t=1
    while c[-1]<=n:
        c.append(math.comb(2*t,t)//(t+1));t+=1
    shifts={}
    for s in range(2,len(f)):
        for t in range(1,len(c)):
            z=f[s]+c[t]
            if z+3<=n:shifts.setdefault(z,[]).append([s,t])
    codes=[];w=[]
    for z,st in sorted(shifts.items()):
        p=n-z
        div=next((q for q in small if p%q==0 and q<p),None)
        if div is not None:codes.append(div);continue
        if isprime(p):
            assert p>2;lucas(p);codes.append(0);w.append({'p':p,'shift':z,'pairs':st});continue
        a=next(a for a in BASES if mr_composite(p,a));codes.append(-a)
    assert len(w)==ct and sum(len(x['pairs']) for x in w)==idx
    cases.append({'n':n,'distinct':ct,'registered':idx,'shift_count':len(shifts),'witnesses':w,'codes':codes})
Path('minima-cert.json').write_text(json.dumps({'format':'positive proper divisor; negative strong Miller-Rabin failure base; zero Lucas-certified odd prime, in increasing distinct shift order','cases':cases,'lucas_nodes':nodes},separators=(',',':'),sort_keys=True)+'\n')
