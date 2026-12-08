"""Emit a standalone Init-only practical cost test of the finite-table pivot evaluator."""
from collections import defaultdict
from itertools import product
import gzip
from math import gcd,prod
from pathlib import Path

p=Path(__file__).resolve().parent
primes=(2,3,23,11,13,5,7,17,19,29,31)
def powers(q,cap):
    a=[1]
    while a[-1]*q<=cap:a.append(a[-1]*q)
    return a
rank={}
for line in (p/'rank-tables.txt').read_text().splitlines():
    a,m,t,*rs=map(int,line.split())
    rank[a,m]=(t,sum(v<<(11*i)for i,v in enumerate(rs)))
param={}; moduli=set()
for q in primes:
    Q=q*powers(q,35)[-1]
    packed=0
    for i in range(71):
        d=i-35
        if not d:continue
        g=gcd(Q,d);m=Q//g;iv=pow(d//g,-1,m)
        moduli.add(m)
        packed+=(g+(m<<10)+(iv<<20))<<(i*30)
    param[q]=packed
out=['import Init','namespace Owner36Benchmark','','def parameters : Nat → Nat']
for q,packed in sorted(param.items()):out.append(f'  | {q} => {hex(packed)}')
out+=['  | _ => 0','','def rankTable : Nat → Nat → Nat × Nat']
for a in primes:
    out.append(f'  | {a}, modulus => match modulus with')
    for m in sorted(moduli):
        if (a,m) in rank:
            t,w=rank[a,m];out.append(f'    | {m} => ({t}, {hex(w)})')
    out.append('    | _ => (0, 0)')
out+=['  | _, _ => (0, 0)','','def options : Nat → Nat → List Nat']
for h in range(3,12):
    om=defaultdict(list)
    for gap in range(36):
        # Follow divisorChoices, iterating the first prime in the slow dimension.
        vals=tuple(prod(t)for t in product(*(powers(q,gap)for q in primes[h:])))
        om[vals].append(gap)
    if len(om)==1:
        out.append(f'  | {h}, _ => [1]');continue
    out.append(f'  | {h}, gap =>')
    for i,(vals,gaps) in enumerate(om.items()):
        pre=('if 'if i==0 else 'else if ') if i<len(om)-1 else 'else '
        cond=f'gap ≤ {gaps[-1]} then ' if i<len(om)-1 else ''
        out.append('    '+pre+cond+'['+', '.join(map(str,vals))+']')
out+=['  | _, _ => []','',(p/'RawPivotBody.lean').read_text()]
rows=[s.split()for s in gzip.open(p/'certificates.tsv.gz','rt')]
for tag,i,j in [('small',27,2)]:
    r=next(r for r in rows if (int(r[0]),int(r[1]))==(i,j))
    out.extend(['set_option maxRecDepth 100000 in','set_option maxHeartbeats 0 in',
             f'theorem {tag} : oneRoot {i} {j} 0x{r[3]} = true := by decide +kernel'])
out+=['','end Owner36Benchmark','']
(p/'Owner36RawBenchmark.lean').write_text('\n'.join(out))
