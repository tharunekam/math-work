"""Pure modular chart for degree 20, using only existing certificates."""
from pathlib import Path
import json,math,hashlib
p=Path(__file__).resolve().parent
I=json.loads((p/'upstream-residual-inventory.json').read_text())
records=list(map(json.loads,(p/'log-annotated.jsonl').read_text().splitlines()))
N=20; M=2**20-1; L=5115
rs=[d for d,b,ps in records]+[r['d'] for r in I['eliminated_by_agreement']]+[25559]
assert len(rs)==len(set(rs))==1299
ten=set(I['degree10_nonzero_residues']);four={7,11,13,14}
allowed=[x for x in range(L) if x%15 in four and x%1023 in ten]
assert len(allowed)==260
orb=lambda x,m:[(x<<k)%m for k in range(20)]
seeds=sorted({min(orb(x,L)) for x in allowed})
assert len(seeds)==13
normal=[0]*L
for x in allowed:
    s=min(orb(x,L));k=orb(x,L).index(s)
    normal[x]=seeds.index(s)*20+k
    assert (x<<k)%L==s
positive=[1057,pow(1057,-1,M),M-1]
pos={y for x in positive for y in orb(x,M)}
assert len(pos)==60
mark={}; ref=[]
for i,r in enumerate(rs):
    for y in (r,pow(r,-1,M)):
        for j,e in enumerate(orb(y,M)):
            rel=e==(r<<j)%M or e*r%M==2**j
            assert rel
            mark.setdefault(e,i*20+j)
counts=[0,0,0]; positive_e=[]
for i,s in enumerate(seeds):
    row=[]
    for j in range(205):
        e=s+L*j;assert e<M
        if math.gcd(e,M)!=1: c=0;counts[0]+=1
        elif e in pos:
            c=0;counts[1]+=1;positive_e.append(e)
        else: c=mark[e];counts[2]+=1
        row.append(c)
    ref.append(row)
assert counts==[65,3,2597]
assert sorted({rs[c//20] for i,s in enumerate(seeds) for j,c in enumerate(ref[i]) if (e:=s+L*j) not in pos and math.gcd(e,M)==1})==sorted(rs)
def pack(v,k):return hex(sum(x<<(j*k) for j,x in enumerate(v)))
d=dict(modulus=M,projected_modulus=L,q=M//L,allowed_count=len(allowed),seeds=seeds,
    positive_family_representatives=positive,positive_normalized=positive_e,class_rows=counts,
    reference_order=rs,model='first 1288 recorded rows, then ten agreement classes, then normalized-square class',
    normal_width=9,normal=pack(normal,9),lift_width=15,lifts=[pack(v,15) for v in ref],
    exponents=pack(rs,20),seed_width=13,seed_words=pack(seeds,13))
(p/'crt-cover.json').write_text(json.dumps(d,indent=2)+'\n')
print('seeds',seeds,'positive',positive,'normalized positive',positive_e,'cells',counts)
