"""Fit all prime-47 sampled keys and the distinct proper-factor requests of prime-61 into one table."""
from pathlib import Path
import hashlib
import json
import math
import re

here=Path(__file__).resolve().parent
base=here/'SupportElidedFactored.lean'
if not base.exists(): [base]=(here/'proofs').glob('*.lean')
src=base.read_text()
assert hashlib.sha256(src.encode()).hexdigest()=='e7122b0587d34eeb971798ee4c6499b6a2a6c32ccf237a017b8317ac95153e5f'
profile=here.parent/'full-lifted/residual-profile.json'
initial=here.parent/'full-lifted/proper-cache.json'
if not profile.exists():
    profile=here.parents[2]/'compact-release/predict-cutoffs/cached-search/cache-plan.json'
    initial=here.parents[2]/'compact-release/isolated-ranked/residual-cache/proper-cache.json'
P=json.loads(profile.read_text())['rows']
proved={int(q):int(d) for q,_,d in json.loads(initial.read_text())['checked_entries']}
targets={int(r[0]):(proved.get(int(r[0]),0),int(r[1])) for r in P if r is not None}
before=set(targets)
def table(name):
    m=re.search(r'private def '+name+r' : Array ℕ := #\[(.*?)\]',src,re.S)
    return [int(x,0) for x in m[1].replace('\n','').split(',') if x.strip()]
bins,A,B=map(table,['w47FactorBins','w47BloomA','w47BloomB'])
prim=int(re.search(r'private def PRIM : ℕ :=\s*(\d+)',src)[1])
def small(q):return q>13 and any(q%d==0 for d in (3,5,7,11,13))
def slow(q):
    return q<=1 or q>499 and math.gcd(q,prim)!=1 or (q<2**128 and (q<=499 or q>249001) and
        ((q>2 and pow(2,q-1,q)!=1) or (q>3 and pow(3,q-1,q)!=1)))
def bit(a,m,x):k=x%m;return (a[k//128]>>(k%128))&1
def residual(q):
    g=math.gcd(q,prim*bins[q%251])
    return 1<g<q or (q<=1 or q==g or bit(A,32611,q) and bit(B,32423,q)) and slow(q)
outer=json.loads((here/'prime61-query-inputs.json').read_text())
assert sum(n for _,n,_ in outer)==89023
for qs,n,ds in outer:
    q,d=int(qs),int(ds)
    assert q%d==0 and 1<d<q
    if small(q):continue
    assert residual(q),q
    if q in targets: assert targets[q][0]>0
    else:targets[q]=(d,n)
outer_new=len(targets)-len(before)
survivors=json.loads((here/'prime61-surviving-inputs.json').read_text())
assert sum(n for q,n in survivors)==2922
for val,n in survivors:
    q=int(val)
    assert not small(q) and not residual(q)
    if q in targets:assert targets[q][0]==0
    else:targets[q]=(0,n)
for q,(d,n) in targets.items():
    assert bool(residual(q))==(d!=0) and (not d or 1<d<q and q%d==0)
def primeAbove(n):
    while any(n%d==0 for d in range(2,math.isqrt(n)+1)):n+=1
    return n
def arrange(keys,cap,buckets):
    group=[[] for _ in range(buckets)]
    for q in keys:group[(q+q//65536)%buckets].append(q)
    where=[None]*cap;offsets=[0]*buckets
    for bucket in sorted(range(buckets),key=lambda i:-len(group[i])):
        ks=group[bucket]
        if not ks:continue
        for d in range(4096):
            indices=[((q+q//1048576)%cap+d*(1+(q%65521)%(cap-1)))%cap for q in ks]
            if len(set(indices))==len(ks) and all(where[i] is None for i in indices):
                for i,q in zip(indices,ks):where[i]=q
                offsets[bucket]=d;break
        else:return None
    return where,offsets
keys=sorted(targets)
cap=primeAbove((len(keys)*109+99)//100)
for divisor in (4,3,5,2):
    buckets=primeAbove(len(keys)//divisor)
    allocation=arrange(keys,cap,buckets)
    if allocation:break
assert allocation
where,offsets=allocation
exact_ds=sorted({d for q,(d,_) in targets.items() if d!=0 and not(q>499 and prim%d==0)})
rank={d:i+1 for i,d in enumerate(exact_ds)}
stride=1<<len(exact_ds).bit_length()
def broad(q,d):return d>1 and q>499 and prim%d==0
def encode(q):
    if q is None:return 0
    d,_=targets[q]
    if broad(q,d):return 2*d+1
    return 2*(q*stride+(rank[d] if d else 0))
words=list(map(encode,where))
offbits=max(1,max(offsets).bit_length())
offpages=[sum(d<<(offbits*j) for j,d in enumerate(offsets[i:i+32])) for i in range(0,len(offsets),32)]
def hint(q):
    h=(q+q//65536)%buckets
    step=(offpages[h//32]>>(offbits*(h%32)))%2**offbits
    ix=((q+q//1048576)%cap+step*(1+(q%65521)%(cap-1)))%cap
    val=words[ix]
    if val&1:
        d=val//2
        return d if q>499 and q%d==0 else None
    w=val//2
    if w and w//stride==q:return ([0]+exact_ds)[w%stride]
    return None
assert all(hint(q)==targets[q][0] for q in keys)
assert all(small(int(q)) or hint(int(q)) and int(q)%hint(int(q))==0 for q,n,d in outer)
assert all(hint(int(q))==0 for q,n in survivors)
def arr(xs):
    return '#[\n'+',\n'.join('  '+','.join(hex(v) for v in xs[i:i+16]) for i in range(0,len(xs),16))+']'
lookup=f"""private def hintWords : Array ℕ := {arr(words)}
private def hintOffsets : Array ℕ := {arr(offpages)}
private def hintFactors : Array ℕ := {arr([0,*exact_ds])}
private def hint (q : ℕ) : Option ℕ :=
  let h := (q+q/65536)%{buckets}
  let s := (((hintOffsets[h/32]?).getD 0) >>> ({offbits}*(h%32)))%{1<<offbits}
  let i := ((q+q/1048576)%{cap}+s*(1+(q%65521)%{cap-1}))%{cap}
  let w := (hintWords[i]?).getD 0
  if w%2=1 then
    let d := w/2
    if 499<q ∧ q%d=0 then some d else none
  else
    let n := w/2
    if n≠0 ∧ n/{stride}=q then some ((hintFactors[n%{stride}]?).getD 0) else none

"""
a=src.index('private def hintWords : Array ℕ')
b=src.index('private def guardedResidual',a)
out=(src[:a]+lookup+src[b:]).encode()
def blob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
stats={'source_bytes':len(out),'source_blob':blob(out),'sha256':hashlib.sha256(out).hexdigest(),'base_blob':blob(src.encode()),
 'prime47_profile_keys':len(before),'prime47_recorded_residual_occurrences':sum(n for d,n in (targets[q] for q in before)),
 'prime61_extra_positive_keys':outer_new,'prime61_extra_surviving_keys':len(keys)-len(before)-outer_new,'prime61_retained_successor_count':2922,'distinct_retained_successor_primes':len(survivors),'prime61_positive_occurrences':89023,'prime61_remaining_after_small':sum(n for q,n,d in outer if not small(int(q))),
 'total_keys':len(keys),'slots':cap,'displacement_buckets':buckets,'maximum_displacement':max(offsets),
 'primorial_divisor_hints':sum(broad(q,targets[q][0]) for q in keys),'exact_other_divisors':len(exact_ds),'above_499_factors':sum(d>499 for d in exact_ds),
 'all_original_lookups_correct':True,'all_prime61_positive_queries_have_a_finite_divisor':True,
 'source_scope':'The original small classifier or the new finite table gives a checked proper divisor for every demanded prime61 positive check. All 2922 retained successor lookups return the same original negative answer. Each of all original 970 published frequent prime47 queries returns its old result. In any new wildcard slot, returning a divisor requires q>499 and an actual divisor of both q and the original primorial, so the original gcd classifier also succeeds. Other nonmatching slots fall through to the original classifier. No new upstream stock acceptance is claimed.'}
(here/'joint-hints.json').write_text(json.dumps(stats,indent=2)+'\n')
(here/'JointHints.lean').write_bytes(out)
print(json.dumps(stats))
assert len(out)<=524288
