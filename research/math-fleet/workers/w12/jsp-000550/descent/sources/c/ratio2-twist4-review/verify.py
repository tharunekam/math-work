from ast import literal_eval
import json,re
from fractions import Fraction
from itertools import product
from pathlib import Path
from finite_jacobian import jacobian
from residue_flags import residue_flags,centers,MASKS
base=Path(__file__).resolve().parent
source=base.parent.parent/'general/ratio2/twist4-certificate'
expect=json.loads((source/'receipt.json').read_text())
def count_at_seven():
    p=7
    def val(a,b):
        r=s=0
        for k in (9,32,0,-100,0,32,36):r,s=(r*a+3*s*b+k)%p,(r*b+s*a)%p
        return r,s
    char=lambda x: 0 if x%p==0 else (1 if x%p in (1,2,4) else -1)
    n1=p+2+sum(char(val(a,0)[0]) for a in range(p));n2=p*p+2
    for a,b in product(range(p),repeat=2):
        r,s=val(a,b);n2+=char(r*r-3*s*s)
    return (n1*n1+n2)//2-p
assert count_at_seven()==expect['good_order_7']==143
def rows(name,tag):
    return [literal_eval(x[len(tag):].replace(']~',']')) for x in (base/name).read_text().splitlines() if x.startswith(tag)]
def sqdef(k):return 1 if k%2 else (3 if k%4==2 else 2)
disks=set()
for iv in (0,1):
    for t in range(0,256,2 if iv else 1):
        a,b=(t,1) if iv else (1,t)
        A=b**5-2*a**5;B=-5*(b**3-2*a**3);C=4*(b-2*a)
        for k in range(256):
            if sqdef(b*k)-sqdef(a*k)==1 and (A*k**4+B*k*k+C)%256==0:disks.add((iv,t,(2*A*k*k+B)%256))
edges={(i,t):ms for i,t,ms in rows('edge_receipt.txt','INDEPENDENT EDGE ')}
assert sorted([*d,edges[d[:2]]] for d in disks)==expect['dyadic_disks']
assert len(disks)==128 and len(edges)==128
def numbers(s):return list(map(Fraction,re.findall(r'-?\d+(?:/\d+)?',s)))
loglines=(base/'log_receipt.txt').read_text().splitlines()
gens=numbers(loglines[0]);G=[(2*a,b) for a,b in zip(gens[::2],gens[1::2])]
assert [[str(v) for v in u] for u in G]==expect['generator_logs']
def pair(x,y):
    a=2*x;b=(y-123*a)/2
    return (int(a)%8,int(b)%8) if a.denominator==b.denominator==1 else None
avail={m:set() for m in MASKS}
for line in loglines[1:-1]:
    iv,t,z,x,y=numbers(line)
    assert [int(iv),int(t),int(z),str(x),str(y)] in expect['point_logs']
    for m in edges[int(iv),int(t)]:avail[m].add(pair(x,y))
V={m:set() for m in MASKS}
for v in product(range(1,24,2),range(1,24,2),range(0,24,2),range(24)):
    pos=pair(sum(g[0]*k for g,k in zip(G,v))/2,sum(g[1]*k for g,k in zip(G,v)))
    for m in MASKS:
        if pos in avail[m]:V[m].add(v)
assert all(len(s)==5184 for s in V.values())
mod3ker=set(product(range(3),repeat=4))
stages=[]
for raw in rows('residue_fields.txt','RESIDUE DATA '):
    p=raw[0];cases=centers(p);flags=residue_flags(raw,sorted({t for t,z in cases}))
    old=next(s for s in expect['good_flags'] if s[0]==p)
    assert flags==dict(old[3]),(p,flags,old)
    n,reps=jacobian(p)
    assert n==expect['groups'][str(p)]['2'][0]
    coeff,toindex=reps(24);c3,_=reps(3);mod3ker={v for v in mod3ker if not c3(v)}
    loc={P:toindex(*P) for P in cases if any(P[0] in flags[m] for m in MASKS)}
    for m in MASKS:
        opt={z for P,z in loc.items() if P[0] in flags[m]};V[m]={v for v in V[m] if coeff(v) in opt}
    stages.append([p,[len(V[m]) for m in MASKS]])
    print('PRIME',p,'order',n,'directions',[len(flags[m]) for m in MASKS],'remaining',stages[-1][1],flush=True)
assert mod3ker=={(0,0,0,0)} and stages==expect['stages'] and all(not x for x in V.values())
print('FULL INTERSECTION EMPTY; mod-three kernel only zero.')
