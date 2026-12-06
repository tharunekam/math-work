"""Independent integer-only verification: CRT and recursive Pocklington."""
from math import gcd,prod
import json
J=json.load(open('pointwise_certs.json'))
C={int(p):rows for p,rows in J['certs'].items()};done=set()
def check(p):
 if p in done:return
 if p==2:assert C[p]==[]
 else:
  assert p>2 and p%2==1
  rows=C[p];assert len({q for q,e,a in rows})==len(rows)
  F=1
  for q,e,a in rows:
   assert 2<=q<p and e>=1 and 1<a<p
   check(q);F*=q**e
   assert (p-1)%q==0 and pow(a,p-1,p)==1
   assert gcd(pow(a,(p-1)//q,p)-1,p)==1
  assert F*F>p and (p-1)%F==0
 done.add(p)
for p in C:check(p)
for row in J['examples']:
 n,p,s,t,m=(row[k] for k in ('n','p','s','t','modulus'));r={int(k):v for k,v in row['residues'].items()}
 assert n>=5 and 0<=n<m and m==prod(r) and all(n%q==x for q,x in r.items())
 assert all(gcd(q,h)==1 for q in r for h in r if q!=h)
 assert s>=2 and t>=2 and p>2 and p%2==1 and p in done
 f=[0,1]
 for _ in range(2,max(s,t)+1):f.append(sum(f[-2:]))
 assert f[s]%2 or f[t]%2
 assert n==p+f[s]+f[t]**2
 print('exact pointwise witness',n,'=',p,'+',f[s],'+',f[t],'^2; indices',s,t)
print('PASS',len(J['examples']),'CRT-adverse inputs;',len(done),'Pocklington nodes')
