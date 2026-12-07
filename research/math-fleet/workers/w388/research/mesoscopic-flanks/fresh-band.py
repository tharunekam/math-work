"""For an unchanged original cover, certify optimum growth over consecutive fresh primes."""
from pathlib import Path
from math import isqrt
import hashlib,json
D=Path(__file__).parent
data=(D/'gap-769552.json').read_bytes();base=json.loads(data);H=base['gap']-1;x=base['last_prime'];M=2600;B=110000
sieve=bytearray([1])*160001;sieve[:2]=b'\0\0'
for p in range(2,isqrt(len(sieve))+1):
 if sieve[p]:sieve[p*p::p]=bytes(len(sieve[p*p::p]))
primes=[p for p in range(2,x+1)if sieve[p]];fresh=[p for p in range(x+1,len(sieve))if sieve[p]][:M]
assert len(primes)==len(base['residues'])==10070 and len(fresh)==M
arms=[]
for orient,anchor in [(-1,0),(1,H+1)]:
 hit=bytearray(B+1)
 for p,a in zip(primes,base['residues']):
  i=(orient*(a-anchor))%p;hit[i::p]=bytes([1])*len(hit[i::p])
 arm=[i for i,b in enumerate(hit)if not b];assert arm[0]==0 and len(arm)>M+1;arms.append(arm)
L,R=arms
def has_multiple(p,lo,hi):return (lo+2*p-1)//(2*p)<=hi//(2*p)
rows=[];firstFailure=None;best=None
for m,q in enumerate(fresh,1):
 bonus,li=max((L[i]+R[m-i],i)for i in range(m+1))
 # The minimal amount exceeding that one-prefix-per-prime optimum is bonus+1.
 # The maximum possible separation within that enlarged interval is H+bonus.
 # Within one arm all surviving sites are even and the diameter is at most bonus.
 distinct=bonus<2*fresh[0]
 bad=[p for p in fresh[:m] if has_multiple(p,H+1,H+bonus)]
 exact=distinct and not bad
 rows.append([m,q,H+bonus,li,bonus,len(bad),exact])
 if not exact and firstFailure is None:firstFailure=rows[-1]
 if exact:best=rows[-1]
report={'old_vector_sha256':hashlib.sha256(data).hexdigest(),'cutoff':x,'old_width':H,
'first_new_prime':fresh[0],'largest_certified_no_collision_row':best,'first_possible_cross_collision':firstFailure,
'columns':['fresh_primes','cutoff','one_point_lower_width','left_count','total_extra','potential_cross_pair_primes','exact_for_frozen_original'],
'rows':rows}
(D/'fresh-band-results.json').write_text(json.dumps(report,separators=(',',':'))+'\n')
print('first',rows[0], '100',rows[99], '1000',rows[999], 'last exactly certified',best,'first cross-compatible',firstFailure)
# Materialize the endpoint-optimal extended vector at the last cutoff with an empty collision band.
m,q,width,i,bonus,*_=best;left=1-L[i];right=H+R[m-i];assert right-left+1==width
sites=[-v for v in L[:i]] + [H+1+v for v in R[:m-i]]
assert len(sites)==m and len(set(sites))==m
res=base['residues']+[v%p for p,v in zip(fresh[:m],sites)]
ps=primes+fresh[:m]
check=bytearray(width+2);anchor=left-1
for p,a in zip(ps,res):
 z=(a-anchor)%p;check[z::p]=bytes([1])*len(check[z::p])
assert check[0]==check[-1]==0 and all(check[1:-1])
v={'prime_count':len(ps),'last_prime':q,'gap':width+1,'residues':[(a-anchor)%p for p,a in zip(ps,res)]}
f=D/f'gap-{width+1}-at-{q}.json';f.write_text(json.dumps(v,separators=(',',':'))+'\n')
print(f.name,hashlib.sha256(f.read_bytes()).hexdigest())
