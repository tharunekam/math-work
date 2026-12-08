from itertools import product, accumulate
from math import isqrt
from collections import Counter
from pathlib import Path
import hashlib

def divisors(n):
    return sorted({v for d in range(1,isqrt(n)+1) if n%d==0 for v in (d,n//d)})

def palette(x,y,p):
    return x*y+len({p[i] for i,active in enumerate((True,x>0,y>0,x>1,y>1)) if active})

def rows_from_delta():
    for line in Path('input.delta').read_text().splitlines():
        m,*ds=line.split()
        yield from ((int(m),c) for c in accumulate(int(d,36) for d in ds))

rows=list(rows_from_delta())
assert len(rows)==len(set(rows))==730
# Enumerate all canonical restricted growth strings independently.
parts=[p for p in product(range(5),repeat=5) if p[0]==0 and all(p[i]<=1+max(p[:i]) for i in range(1,5))]
assert len(parts)==52
w=[]; residual=[]; tests=0
for m,c in rows:
    # The m palette is possible only if positive x*y lies in [m-5,m-1].
    candidates=[(x,(m-j)//x) for j in range(1,6) for x in divisors(m-j)]
    found=None
    for t in range(1,6):
        for a in divisors(c-t):
            b=(c-t)//a
            if not 2<=a<=b: continue
            # A subset with x*y=0 sees at most five colors; all m>5.
            fitting=[(x,y) for x,y in candidates if x<=a and y<=b]
            for p in parts:
                if len(set(p))!=t: continue
                tests+=1
                if all(palette(x,y,p)!=m for x,y in fitting):
                    assert palette(a,b,p)==c
                    found=(m,c,a,b,t,*p)
                    break
            if found: break
        if found: break
    if found: w.append(found)
    else: residual.append((m,c))

def csv(name,header,data):
    b=(header+'\n'+''.join(','.join(map(str,r))+'\n' for r in data)).encode()
    Path(name).write_bytes(b)
    print(name, hashlib.sha256(b).hexdigest())

csv('input.csv','m,c',rows)
csv('witnesses.csv','m,c,a,b,t,tail,at,bt,aa,bb',w)
csv('residuals.csv','m,c',residual)
print('partitions',len(parts),'pairs',len(rows),'tests',tests,'certified',len(w),'residuals',len(residual),'hist',sorted(Counter(r[4] for r in w).items()))
