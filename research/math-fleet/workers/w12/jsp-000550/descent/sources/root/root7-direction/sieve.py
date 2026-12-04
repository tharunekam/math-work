"""Test a *single* global measured Selmer coset against common rational directions."""
from pathlib import Path
import json,math
P=Path(__file__).resolve().parent
MASKS=(1<<256)-1
bits={r:sum(1<<m for m in range(256) if (r&m).bit_count()%2) for r in range(256)}
def integral_t(p,t,squares):
 if t==p:return True
 A=(pow(t,5,p)-2)%p;B=(-5*(pow(t,3,p)-2))%p;C=(4*(t-2))%p
 if A:
  delta=(B*B-4*A*C)%p
  return any(((-B+z)*pow(2*A,-1,p))%p in squares for z in squares.get(delta,[]))
 return C==0 if not B else (-C*pow(B,-1,p))%p in squares
def screen(p,ks):
 squ={}
 for x in range(p):squ.setdefault(x*x%p,[]).append(x)
 T0=18;rec={};combined=[]
 for _,gg,q,ec,roots in ks:
  assert q*q%p==gg[0] and q and gg[-1]
  assert len({e[0] for e in roots})==len(roots);A,B,C=ec
  for lam,code,j in roots:assert (lam**3+A*lam**2+B*lam+C)%p==0 and (3*lam*lam+2*A*lam+B)%p
  def mask_for_X(X):
   ans=MASKS
   for lam,code,j in roots:
    u=1 if X is None else ((3*lam*lam+2*A*lam+B)%p if X==lam else (X-lam)%p)
    assert u
    ans&=(MASKS^bits[code]) if u in squ else bits[code]
   return ans
  choices=[]
  for t in range(p+1):
   if t==p:
    xs=[2*q*w%p for w in squ.get(gg[4],[])]
   elif (9*t-T0)%p==0:
    xs=[None,(gg[1]*gg[1]*pow(4*q*q,-1,p)-gg[2])%p]
   else:
    z=(9*t-T0)%p;g=sum(c*pow(z,i,p) for i,c in enumerate(gg))%p;inv=pow(z*z,-1,p)
    xs=[(2*q*(w+q)+gg[1]*z)*inv%p for w in squ.get(g,[])]
   m=0
   for X in xs:m|=mask_for_X(X)
   choices.append(m)
  combined.append(choices)
 for t in range(p+1):
  m=MASKS
  for choices in combined:m&=choices[t]
  rec[t]=m
 controls=[(2,1),(1,2),(-4,1),(8,7),(-10,13)];con=[rec[(a*pow(b,-1,p))%p if b%p else p] for a,b in controls]
 assert all(con),('known global direction eliminated',p)
 sub=0;pre=0
 for t,m in rec.items():
  pre|=m
  if integral_t(p,t,squ):sub|=m
 return dict(prime=p,degree_one_K_places=len(ks),degree_one_M_places=sum(len(x[4]) for x in ks),before_integer_test=hex(pre),surviving=hex(sub),known_directions=[hex(v) for v in con],allowed_integer_t_counts_by_coset=[sum(integral_t(p,t,squ) and bool(m>>j&1) for t,m in rec.items()) for j in range(256)] if p<=61 else None)
rows=[screen(*v) for v in map(json.loads,(P/'places.jsonl').read_text().splitlines())]
res=pre=MASKS;snapshot=[];control=[MASKS]*5
for v in rows:
 old=res.bit_count();res&=int(v['surviving'],16);pre&=int(v['before_integer_test'],16)
 if res.bit_count()!=old:snapshot.append([v['prime'],res.bit_count()])
 for j,k in enumerate(v['known_directions']):control[j]&=int(k,16)
assert all(control);assert len(rows)==34
(P/'sieve-data.json').write_text(json.dumps(rows,separators=(',',':'))+'\n')
print(json.dumps(dict(primes=len(rows),exact_measured_cosets=256,before_integral_test=pre.bit_count(),surviving_cosets=[i for i in range(256) if res>>i&1],reductions=snapshot,known_rational_directions_joint_counts=[x.bit_count() for x in control],new_nonmatching_cosets_remaining=sum(res>>j&1 for j in range(128,256)),original_solved=False),indent=2))
