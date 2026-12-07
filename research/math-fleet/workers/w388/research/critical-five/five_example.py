from fractions import Fraction
import hashlib,json,sys
from pathlib import Path

x=int(sys.argv[1]) if len(sys.argv)>1 else 100000
eps=Fraction(1,20)
N=((1+eps)*x-2)//5
top=5*N+2
pr=bytearray([1])*(top+1);pr[:2]=bytes(2)
for i in range(2,int(top**0.5)+1):
    if pr[i]:
        pr[i*i::i]=bytes(len(pr[i*i::i]))
P=[p for p in range(2,x+1) if pr[p] and p%5 in (2,3)]
def site(s):return N+((s if s%5==2 else -s)-2)//5
rows={p:(N-2*pow(5,-1,p))%p for p in P}
qrole=[q for q in P if 5*q>x and q%5==2]
used=set();matched=[];E=0;ds={}
for p in P:
    if not x<10*p<2*x:continue
    for q in qrole:
        r=10*p-q
        if not x<5*r<5*x or not pr[r]:continue
        assert r%5==3
        E+=1
        for v in (p,q,r):ds[v]=ds.get(v,0)+1
        if p in used or q in used or r in used:continue
        matched.append((p,q,r));used.update((p,q,r))
external=[p for p in range(x+1,top+1) if pr[p] and p%5 in (2,3) and 0<=site(p)<=2*N]
assert len(matched)>=len(external),(len(matched),len(external))
for (p,q,r),hole in zip(matched,external):
    assert (site(q)-site(r))%p==0 and abs(site(q)-site(r))==2*p
    rows[p]=site(q)%p;rows[q]=site(p)%q;rows[r]=site(hole)%r
hits=bytearray(2*N+1)
for p,cls in rows.items():
    hits[cls::p]=bytes([1])*len(hits[cls::p])
assert all(hits)
dy={k:v for k,v in sorted(rows.items())}
enc=json.dumps(dy,separators=(',',':')).encode()
out={'cutoff':x,'height':top,'N':N,'column_count':2*N+1,'source_prime_classes':[2,3],
     'prime_rows':len(rows),'edges':E,'degree_square_sum':sum(d*d for d in ds.values()),
     'matching_lower':str(Fraction(E*E,sum(d*d for d in ds.values()))),'greedy_matching':len(matched),
     'used_triples':len(external),'holes_after_assignment':hits.count(0),'rows_sha256':hashlib.sha256(enc).hexdigest()}
print(json.dumps(out,indent=2))
