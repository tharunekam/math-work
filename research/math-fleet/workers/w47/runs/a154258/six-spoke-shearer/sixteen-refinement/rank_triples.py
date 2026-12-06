"""Targeted exact triple-support caps for W47 six-coordinate incidence.
All primes of exact period 2mD must be split and divide the primitive
Lucas quotient (the established W47 rank lemma). The modular screen is a
superset, not a primality assumption. Exact integer tail-product budget.
"""
from rank15 import *
from pathlib import Path
out=[]
def refine(J,stem,allowed):
 old=R.copy();seen=set();rows=[]
 assert Path(stem+'_fib.txt').read_bytes()==Path(stem+'_luc.txt').read_bytes()
 for line in open(stem+'_fib.txt'):
  mask,m,J0,tests,B,bit,cap,nh,*hits=map(int,line.split()); S=tuple(q for i,q in enumerate(V) if mask>>i&1);U=frozenset(S);h=2*m*prod(S);i=m==3
  assert len(S)==3 and U<=allowed and m in (1,3) and J0==J and (U,m) not in seen;seen.add((U,m))
  assert len(hits)==nh and hits==sorted(set(hits)) and all(p>h and p<=h*J+1 and p%h==1 and p%5 in (1,4) for p in hits)
  n=primitive(S,1)
  if m==3:n,r=divmod(primitive(S,3),n);assert not r
  valid=[p for p in hits if n%p==0]
  tail=h*(J+1)+1
  assert all(p<tail for p in valid)
  # A putative collection of K distinct primes uses at most len(valid)
  # cheap factors. For K>=len(valid), its product is at least the
  # product of all cheap candidates times tail^(K-len(valid)).
  cheap=prod(valid);assert cheap<=n
  k=0;z=cheap
  while z*tail<=n:z*=tail;k+=1
  assert z<=n<z*tail
  a=list(R[U]);a[i]=min(a[i],len(valid)+k);R[U]=tuple(a)
  rows.append({'J':J,'S':S,'m':m,'tests':tests,'screen_hits':hits,'quotient_hits':valid,'quotient_sha256':__import__('hashlib').sha256(n.to_bytes((n.bit_length()+7)//8,'big')).hexdigest(),'bits':n.bit_length(),'tail':tail,'tail_count':k,'old':old[U][i],'new':a[i]})
 assert seen=={(frozenset(s),m) for s in combinations(sorted(allowed),3) for m in (1,3)}
 print('triple screen J',J,'caps improved',sum(x['new']<x['old'] for x in rows),'screened',sum(x['tests'] for x in rows),'hits',sum(len(x['screen_hits']) for x in rows),'valid',sum(len(x['quotient_hits']) for x in rows),flush=True)
 out.extend(rows)
refine(10000000,'screen_rank_3_10m',frozenset(V))
refine(20000000,'screen_rank_3_20m',frozenset((7,13,17,23,29,31)))
if __name__=='__main__':
 Path('triple_caps.json').write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
