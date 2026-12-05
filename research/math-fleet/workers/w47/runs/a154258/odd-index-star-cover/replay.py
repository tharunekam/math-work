#!/usr/bin/env python3
"""Independent recurrence/sieve replay of every finite exclusion and open case."""
import json,math,itertools
D=json.load(open('certificates.json'))
maxp=max(2*(r['processed']//2+2)*r['q']+1 for b in D for r in b['rows'])
sieve=bytearray(b'\1')*(maxp+1);sieve[:2]=b'\0\0'
for i in range(2,math.isqrt(maxp)+1):
 if sieve[i]:sieve[i*i::i]=b'\0'*((maxp-i*i)//i+1)
maxn=max(r['B']*r['q'] for b in D for r in b['rows']); F=[0,1]
for i in range(maxn+1):F.append(F[-1]+F[-2])
rows=exclusions=0
for b in D:
 B,Q=b['B'],b['Q'];assert Q*(Q-1)*8**(B//2)>3*13**(B//2)
 assert (Q-1)*(Q-2)*8**(B//2)<=3*13**(B//2)
 assert [r['q'] for r in b['rows']]==[q for q in range(5,max(6,Q)) if sieve[q] and B%q]
 for r in b['rows']:
  q=r['q'];G=math.gcd(F[B*q],F[B*q+1]-1);base=math.gcd(F[B],F[B+1]-1)
  assert G==int(r['G']) and base==int(r['base_G'])
  N=G;seen=[];counted=[]
  ps=([5] if q==5 else [])+[2*(i//2+1)*q+2*(i%2)-1 for i in range(r['processed'])]
  for p in ps:
   if not sieve[p]:continue
   e=0
   while N%p==0:N//=p;e+=1
   if e:
    seen.append([p,e])
    if base%p:counted.append(p)
  assert seen==r['stripped'] and counted==r['counted'] and N==int(r['remaining'])
  k=max(0,q-len(counted));i=r['processed'];bound=math.prod(2*(j//2+1)*q+2*(j%2)-1 for j in range(i,i+k));assert bound==int(r['lower'])
  if r['status']=='excluded':assert k>0 and bound>N;exclusions+=1
  elif r['status']=='not_excluded_count':assert k==0
  else:assert i==8192 and k>0 and bound<=N
  rows+=1
 print('B',B,'Q',Q,'unresolved',b['unresolved'])
# Audit complete Fibonacci odd-coordinate orbits, independent of the certificate code.
num=vals=0
for p in range(3,5001,2):
 if not sieve[p]:continue
 a,b=0,1;v=[]
 while True:
  v.append(a);a,b=b,(a+b)%p
  if (a,b)==(0,1):break
 T=len(v);d=T&-T
 assert d>=2 and len(set(v[::d]))==T//d
 num+=1;vals+=T//d
print('CERTIFICATES',rows,'EXCLUDED',exclusions,'UNRESOLVED',rows-exclusions)
print('ODD-ORBIT AUDIT',num,'primes',vals,'Fibonacci values')
# Complete base prime set for the 15 B with no unresolved q.
for rec in D:
 B=rec['B']
 if rec['unresolved']:continue
 G=math.gcd(F[B],F[B+1]-1)
 ps=[p for p in range(3,G+1,2) if G%p==0 and sieve[p]]
 print('BASE',B,'G',G,'odd primes',ps)
 if B in (8,16):
  T=B;bad=[]
  for residues in itertools.product(*(range(p) for p in ps)):
   if all(any((F[t]**2-r)%p==0 for p,r in zip(ps,residues)) for t in range(T)):bad.append(residues)
  assert not bad
print('ALL CHECKS PASS')
