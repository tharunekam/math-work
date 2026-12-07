"""Provide exact proper-factor hints over a finite 210-residue table and replay every input."""
from pathlib import Path
import hashlib
import json
import math
import re

here=Path(__file__).resolve().parent
base=here/'SupportElidedFactored.lean'
if not base.exists():
    [base]=(here/'proofs').glob('*.lean')
src=base.read_text()
assert hashlib.sha256(src.encode()).hexdigest()=="e7122b0587d34eeb971798ee4c6499b6a2a6c32ccf237a017b8317ac95153e5f"
def arr(name):
    match=re.search("private def "+name+r" : Array ℕ := #\[(.*?)\]",src,re.S)
    return [int(x,0) for x in match[1].replace("\n","").split(",") if x.strip()]
bins,bloom_a,bloom_b=map(arr,["w47FactorBins","w47BloomA","w47BloomB"])
prim=int(re.search(r"private def PRIM : ℕ :=\s*(\d+)",src)[1])
def bit(table,modulus,q):
    ix=q%modulus
    return (table[ix//128]>>(ix%128))&1
def old(q):
    small=q>13 and any(q%p==0 for p in (3,5,7,11,13))
    if small:
        return True
    g=math.gcd(q,prim*bins[q%251])
    if 1<g<q:
        return True
    if not (q<=1 or g==q or bit(bloom_a,32611,q) and bit(bloom_b,32423,q)):
        return False
    return q<=1 or (q>499 and math.gcd(q,prim)!=1) or (q<2**128 and (q<=499 or q>249001) and
        ((q>2 and pow(2,q-1,q)!=1) or (q>3 and pow(3,q-1,q)!=1)))
def booleans(q):
    return q>13 and any(q%p==0 for p in (3,5,7,11,13))
limit=163*163
prime_list=[p for p in range(17,163) if all(p%d for d in range(2,math.isqrt(p)+1))]
assert len(prime_list)==31
residues=[r for r in range(210) if math.gcd(r,210)==1]
assert len(residues)==48
rank=[residues.index(r) if r in residues else 63 for r in range(210)]
rank_word=sum(t<<(6*i) for i,t in enumerate(rank))
tags=[]
for block in range((limit-1)//210+1):
    for r in residues:
        q=block*210+r
        tags.append(next((i for i,p in enumerate(prime_list,1) if p<q and q%p==0),0))
mask=31
page_size=64
pages=[sum(x<<(5*j) for j,x in enumerate(tags[i:i+page_size])) for i in range(0,len(tags),page_size)]
def proposed(q):
    if q<17 or q>=limit:
        return None
    r=rank_word>>(6*(q%210))&63
    if r==63:
        return None
    slot=48*(q//210)+r
    idx=(pages[slot//page_size]>>(5*(slot%page_size)))&mask
    if not idx:
        return 0
    return prime_list[idx-1]
def new(q):
    d=proposed(q)
    return (booleans(q) or (1<d<q and q%d==0)) if d is not None else old(q)
assert all(old(q)==new(q) for q in range(limit))
active=[q for q in range(17,limit) if proposed(q) is not None and not booleans(q)]
original_neg=sum(not old(q) for q in active)
positive=sum(old(q) for q in active)
def as_array(seq):
    return '#[\n'+',\n'.join('  '+','.join(hex(x) for x in seq[i:i+5]) for i in range(0,len(seq),5))+']'
data=f"""private def smallPages : Array ℕ := {as_array(pages)}
private def smallFactors : Array ℕ := {as_array([0,*prime_list])}
private def smallRank : ℕ := {hex(rank_word)}
private def smallHint (q : ℕ) : Option ℕ :=
  if q<17 ∨ {limit}≤q then none else
  let r := (smallRank >>> (6*(q%210)))%64
  if r=63 then none else
  let i := 48*(q/210)+r
  let t := (((smallPages[i/{page_size}]?).getD 0) >>> (5*(i%{page_size})))%32
  some ((smallFactors[t]?).getD 0)

"""
marker="private def hint (q : ℕ) : Option ℕ :="
assert src.count(marker)==1
src=src.replace(marker,data+marker.replace('def hint','def largeHint'))
k="private def guardedResidual (baseline :"
assert src.count(k)==1
src=src.replace(k,"private def hint (q : ℕ) : Option ℕ :=\n  match smallHint q with\n  | some d => some d\n  | none => largeHint q\n\n"+k)
blob=lambda b:hashlib.sha1(f"blob {len(b)}\0".encode()+b).hexdigest()
out=src.encode()
assert len(out)<=524288
(here/'SmallRangeComplete.lean').write_bytes(out)
profile=json.loads((here.parent/'full-lifted/residual-profile.json').read_text())
coverage=sum(int(row[1]) for row in profile["rows"] if row and 17<=int(row[0])<limit and not booleans(int(row[0])) and proposed(int(row[0])) is not None)
receipt={"base_blob":"4a8faec62d712da06d90eecea5fc624d2f5c7c21","source_blob":blob(out),
         "source_sha256":hashlib.sha256(out).hexdigest(),"source_bytes":len(out),"limit_exclusive":limit,
         "all_original_boolean_results_checked":limit,"changes":0,"residue_modulus":210,"retained_residues":48,
         "prime_factor_bank":prime_list,"covered_original_positives":positive,"covered_original_negatives":original_neg,
         "independently_rechecked_input_count":len(active),"cache_coverage_within_previously_sampled_970_slots":coverage,
         "scope":"Checked every integer below 163² including primes, composites and the original classifier's special behavior at zero and one. Positive table hits use a proper divisor and the already kernel-verified generic guard. The range optimization adds coverage beyond the old sampled high-frequency keys; this count only measures overlap. The private source still needs the full official kernel check."}
(here/'small-range.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
