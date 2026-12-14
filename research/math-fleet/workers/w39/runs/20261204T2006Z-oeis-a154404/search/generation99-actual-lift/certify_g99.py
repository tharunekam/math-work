# Independent exact certificates for G99 selected-census minimum targets.
import json, math, sys, hashlib
from collections import Counter
from sympy import isprime, factorint, primerange
from pathlib import Path
small=list(map(int,primerange(3,4094)))
def packet(n):
    nodes={}
    def prove(p):
        if p==2 or str(p) in nodes:return
        fac={int(q):int(e) for q,e in factorint(p-1).items()}
        assert math.prod(q**e for q,e in fac.items())==p-1
        for q in fac:prove(q)
        a=2
        while pow(a,p-1,p)!=1 or any(math.gcd(pow(a,(p-1)//q,p)-1,p)!=1 for q in fac):a+=1
        nodes[str(p)]={'a':str(a),'factors':[[str(q),e] for q,e in sorted(fac.items())]}
    f=[0,1]
    while f[-1]<=n:f.append(f[-1]+f[-2])
    c=[1];t=1
    while c[-1]<=n:c.append(math.comb(2*t,t)//(t+1));t+=1
    h={}
    for s in range(2,len(f)):
        for t in range(1,len(c)):
            if f[s]+c[t]+3<=n:h.setdefault(n-f[s]-c[t],[]).append([s,t])
    codes=[];wins=[];hist=Counter()
    for p,indices in sorted(h.items()):
        if p%2==0:hist['even']+=1;continue
        d=next((q for q in small if q<p and p%q==0),None)
        if d:kind,w='divisor',d
        elif isprime(p):kind,w='prime',0;prove(p);wins.extend([[str(p),s,t] for s,t in indices])
        else:
            a=next((a for a in range(2,100) if pow(a,p-1,p)!=1),None)
            if a:kind,w='fermat',-a
            else:kind,w='divisor',int(next(iter(factorint(p))));assert 1<w<p
        hist[kind]+=1;codes.append(w)
    out={'n':str(n),'odd_codes':codes,'nodes':nodes}
    raw=json.dumps(out,sort_keys=True,separators=(',',':'))+'\n'
    path=Path(str(n)+'-compact.json');path.write_text(raw)
    return {'n':str(n),'pairs':sum(map(len,h.values())),'distinct':len(h),'hist':dict(hist),'winners':wins,'count':len(wins),'lucasNodes':len(nodes),'sha256':hashlib.sha256(raw.encode()).hexdigest(),'bytes':len(raw)}
if __name__=='__main__':
    print(json.dumps([packet(int(n)) for n in sys.argv[1:]],indent=2))
