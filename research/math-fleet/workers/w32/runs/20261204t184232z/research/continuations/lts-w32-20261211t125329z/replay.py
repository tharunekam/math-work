"""Separate exact replay of two-center witnesses and local Cramer obstruction.
No use of shift optimizer or stats. Same-worker arithmetic verification.
"""
import two_group as t, multi_constraints as m
import itertools as it, math, json
from pathlib import Path
from collections import Counter
b=t.b
x,A,B,es=t.setup([5],[13],3,3);Q=x['Q'];groups=x['groups'];ps=x['R']+x['S']+[z[0] for z in x['buffer_certificates']];roots=[b.root_small(p) for p in x['R']+x['S']]+[z[1] for z in x['buffer_certificates']];factors=[b.factor(p,r) for p,r in zip(ps,roots)]

def N(z):return z[0]*z[0]+z[1]*z[1]
def d(u,v):return N(u)+N(v)-2*(u[0]*v[0]+u[1]*v[1])
def divis(a,c):return all(z%N(c)==0 for z in b.mul(a,b.conj(c)))
def va(a,c):
 if a==(0,0):return 10000
 n=0
 while divis(a,c):
  a=tuple(z//N(c) for z in b.mul(a,b.conj(c)));n+=1
 return n

def verify(z,expected):
 AA=[];BB=[]
 for j,g in enumerate(groups):
  typ=g['type'];u,v=z[2*typ:2*typ+2];v*=(-1 if g['h'][typ] else 1);s,e=g['V'];dx=65*(s*u-e*v);dy=65*(e*u+s*v)
  AA.append([(a+dx,c+dy) for a,c in A[j]]);BB.append([(a+dx,c+dy) for a,c in B[j]])
 aa=sum(AA,[]);bb=sum(BB,[]);n=x['n'];assert len(set(aa))==len(set(bb))==n and not set(aa)&set(bb)
 D=[set(),set()];checks=0
 for i,j in it.product(range(len(groups)),repeat=2):
  u,v=groups[i],groups[j];q=x['witness'][v['type']]['q'];same=int(u['type']!=v['type'])
  for a,c in it.product(AA[i],BB[j]):
   s=d(a,c);D[same].add(s)
   for h,p in enumerate(ps):
    assert (s%p==0)==(q%p==0 or u['h'][h]==v['h'][h]);checks+=1
 assert not D[0]&D[1];s=(len(D[0]),len(D[1]));assert s==expected;gcd=math.gcd(*(D[0]|D[1]));rad=max(map(N,aa+bb));assert math.gcd(gcd,Q)==1 and rad<Q**4
 return AA,BB,dict(same=s[0],cross=s[1],K=sum(s),gcd=gcd,radius2_bits=rad.bit_length(),Q4_bits=(Q**4).bit_length(),mixed_edges=n*n,support_checks=checks)
# Baseline plus all seven accepted multi-constraint configurations, exact norm expansion.
records=[];r=json.loads(Path(__file__).with_name('multi-results.json').read_text());_,_,s=verify([0]*4,(960,2592));records.append(s)
for rec in r['checked']:
 AA,BB,s=verify(rec['z'],(960,2590));labs=set();assert s['gcd']==rec['stats']['gcd']
 for h,g,i,j in rec['witnesses']:
  D=[d(a,c) for a,c in it.product(AA[h],BB[g])];assert D[i]==D[j];labs.add(D[i])
 assert len(labs)==2;s.update(witnesses=len(rec['witnesses']),witness_labels=len(labs));records.append(s)
# Recompute Gaussian ideal membership from known split prime valuations; never use xgcd.
# Every U,V has exactly the explicit prime factorizations (Q0*V), so this is exact.
triple=integral=coset=0;bad=Counter();bad_main=0;bad_buffer=0;bad_both=0;parallel=0
for h,g in it.product(range(len(groups)),repeat=2):
 H,G=groups[h],groups[g]
 if H['type']==G['type'] or H['h'][:2]==G['h'][:2]:continue
 U=t.scale(H['V'],65);V=t.scale(G['V'],65);req=[]
 for k,F in enumerate(factors):
  for C in [F,b.conj(F)]:req.append((k,C,min(va(U,C),va(V,C))))
 D=[b.sub(a,c) for a,c in it.product(A[h],B[g])];assert len(set(D))==9
 for i,j,l in it.combinations(range(9),3):
  triple+=1;a,b1=b.sub(D[i],D[j]);c,d1=b.sub(D[i],D[l]);w=N(D[j])-N(D[i]);v=N(D[l])-N(D[i]);den=2*(a*d1-b1*c)
  if not den:parallel+=1;continue
  x0,y0=d1*w-b1*v,a*v-c*w
  if x0%den or y0%den:continue
  integral+=1;T=x0//den,y0//den;fail=set(k for k,C,e in req if va(T,C)<e)
  if not fail:coset+=1
  else:
   bad[tuple(sorted(fail))]+=1;main=bool(fail&{0,1});buf=bool(fail&{2,3,4});bad_main+=main;bad_buffer+=buf;bad_both+=main and buf
assert (triple,integral,coset)==(32256,2688,0)
out=dict(replays=records,triple=triple,parallel=parallel,integral=integral,coset=coset,main_failure=bad_main,buffer_failure=bad_buffer,both_failure=bad_both,fail_patterns=[(list(k),v) for k,v in sorted(bad.items())]);print(json.dumps(out,indent=2));Path(__file__).with_name('replay-results.json').write_text(json.dumps(out,indent=2)+'\n')
