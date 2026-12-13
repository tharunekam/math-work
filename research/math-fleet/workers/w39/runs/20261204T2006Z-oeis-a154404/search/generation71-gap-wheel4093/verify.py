# Exact standalone verification of the g71 minimizer, using only Python integers.
import math
from pathlib import Path
N=7738953496400354605
proved={2}
for line in Path('lucas.tsv').read_text().splitlines():
    p,a,*f=line.split(); p,a=int(p),int(a)
    factors=[tuple(map(int,s.split('^'))) for s in f]
    assert p not in proved and 1<a<p and len({q for q,e in factors})==len(factors)
    assert all(q in proved and e>0 for q,e in factors)
    assert math.prod(q**e for q,e in factors)==p-1
    assert pow(a,p-1,p)==1 and all(math.gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in factors)
    proved.add(p)
fs=[]; a,b=0,1; s=0
while a<=N-3:
    if s>=2: fs.append((s,a))
    a,b=b,a+b; s+=1
cs=[]; t=1
while (c:=math.comb(2*t,t)//(t+1))<=N-3:
    cs.append((t,c)); t+=1
pairs=[(s,t,N-f-c) for s,f in fs for t,c in cs if N-f-c>=3]
cache={}; counts={}
for p in sorted({p for s,t,p in pairs}):
    if p%2==0: kind='even'; assert p>2
    elif p in proved: kind='prime'
    elif any(1<q<p and p%q==0 for q in range(3,4094,2)): kind='divisor'
    else:
        assert any(math.gcd(a,p)==1 and pow(a,p-1,p)!=1 for a in range(2,100))
        kind='fermat'
    cache[p]=kind; counts[kind]=counts.get(kind,0)+1
w=[(s,t,p) for s,t,p in pairs if cache[p]=='prime']
assert len(w)==len({p for s,t,p in w})==8
print('PASS n',N,'pairs',len(pairs),'residuals',len(cache),'nonbase_Lucas_nodes',len(proved)-1,'class_counts',sorted(counts.items()),'distinct_prime_summands',len({p for s,t,p in w}),'indexed_triples',len(w))
for item in w: print(*item)
