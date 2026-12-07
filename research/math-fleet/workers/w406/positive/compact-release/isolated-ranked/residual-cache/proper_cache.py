"""Replace profiled classifier hits by directly checked proper factors and an explicit conservative negative."""
from pathlib import Path
import hashlib,json,math,re

here=Path(__file__).resolve().parent
src=(here/'Isolated.lean').read_text()
profile=json.loads((here/'residual-profile.json').read_text())
assert hashlib.sha256(src.encode()).hexdigest()=='5f3dc0034212049690fc77bd1260ac30e35c9ddeb4c794a9bb46e3964567e05f'
rows=profile['rows']
assert len(rows)==1279
def table(name):
    a=re.search(r'private def '+name+r' : Array ℕ := #\[(.*?)\]',src,re.S)
    return [int(x,0) for x in a[1].replace('\n','').split(',') if x.strip()]
bins,A,B=map(table,['w47FactorBins','w47BloomA','w47BloomB'])
prim=int(re.search(r'private def PRIM : ℕ :=\s*(\d+)',src)[1])
def slow(q):
    if q<=1:return True
    return q>499 and math.gcd(q,prim)!=1 or (q<2**128 and (q<=499 or q>249001)
           and (q>2 and pow(2,q-1,q)!=1 or q>3 and pow(3,q-1,q)!=1))
def bit(t,m,q):
    k=q%m
    return bool((t[k//128]>>(k%128))&1)
def residual(q):
    g=math.gcd(q,prim*bins[q%251])
    return 1<g<q or (q<=1 or q==g or (bit(A,32611,q) and bit(B,32423,q))) and slow(q)
def first_factor(q):
    if q%2==0:return 2
    for d in range(3,math.isqrt(q)+1,2):
        if q%d==0:return d
    raise ValueError(f'No proper factor of {q}')
bank=[];tagByQ={}; counts={'negative':0,'positive':0};need=[]
for i,row in enumerate(rows):
    if row is None:continue
    q,n,positive=row;q=int(q)
    assert i==(q+q//65536)%1279 and q>1 and n>0
    assert residual(q)==positive
    if positive:
        d=first_factor(q)
        assert 1<d<q and q%d==0
        if d not in bank:bank.append(d)
        tagByQ[q]=1+bank.index(d)
        need.append((q,n,d));counts['positive']+=n
    else:
        tagByQ[q]=0;counts['negative']+=n
assert len(tagByQ)==970 and len(need)==749 and counts['positive']==9228657 and counts['negative']==2655482
stride=1<<(len(bank)).bit_length()
words=[]
for row in rows:
    if row is None:words.append(0);continue
    q=int(row[0]);words.append(q*stride+tagByQ[q])
def array(ns):
    return '#[\n'+',\n'.join('  '+','.join(hex(v) for v in ns[i:i+16]) for i in range(0,len(ns),16))+']'
lookup=f"""private def hintWords : Array ℕ := {array(words)}

private def hintFactors : Array ℕ := {array([0,*bank])}

private def hint (q : ℕ) : Option ℕ :=
  let n := (hintWords[(q+q/65536)%1279]?).getD 0
  if n ≠ 0 ∧ n/{stride}=q then some ((hintFactors[n%{stride}]?).getD 0) else none

"""
rule="""private def guardedResidual (baseline : ℕ → Bool) (proposal : ℕ → Option ℕ) (q : ℕ) : Bool :=
  match proposal q with
  | none => baseline q
  | some d => decide (1<d ∧ d<q ∧ q%d=0)

private theorem guardedResidual_sound {baseline : ℕ → Bool} {proposal : ℕ → Option ℕ} {q : ℕ}
    (h : guardedResidual baseline proposal q = true) :
    baseline q = true ∨ ∃ d, 1<d ∧ d<q ∧ q%d=0 := by
  unfold guardedResidual at h
  split at h
  · exact Or.inl h
  · exact Or.inr ⟨_,of_decide_eq_true h⟩

"""
pattern='private def isComp (q : ℕ) : Bool := or (smallComp q) (w47Residual q)'
tail='  · exact not_prime_of_w47Residual hs'
assert src.count(pattern)==src.count(tail)==1
s=src.replace(pattern,lookup+rule+pattern.replace('(w47Residual q)','(guardedResidual w47Residual hint q)')).replace(tail,"""  · rcases guardedResidual_sound hs with original | ⟨d,large,small,divides⟩
    · exact not_prime_of_w47Residual original
    · exact compositeDivisor (d:=d) large small divides""")
(here/'FactoredIsolated.lean').write_text(s)
pilot='import Init\nnamespace MathFleet.W406.CheckedResidualFactor\n'+rule.replace('ℕ','Nat')+'\n#print axioms guardedResidual_sound\nend MathFleet.W406.CheckedResidualFactor\n'
(here/'CheckedResidualFactor.lean').write_text(pilot)
modes=sorted(((f,c) for f,c in ((d,sum(n for q,n,e in need if e==d)) for d in bank)),key=lambda v:-v[1])
r={'source_bytes':len(s.encode()),'source_blob':hashlib.sha1(f'blob {len(s.encode())}\0'.encode()+s.encode()).hexdigest(),
 'source_sha256':hashlib.sha256(s.encode()).hexdigest(),'pilot_sha256':hashlib.sha256(pilot.encode()).hexdigest(),
 'hit_slots':len(tagByQ),'positive_slots':len(need),'negative_slots':len(tagByQ)-len(need),'proper_factors':len(bank),
 'max_factor':max(bank),'power_of_two_stride':stride,'coverage':counts,'total_profiled_calls':76043985,
 'factor_counts':modes,'checked_entries':[[q,n,d] for q,n,d in need],
 'scope':'For each profiled value the original residual predicate was replayed on its exact own gcd/Bloom/Fermat tables. Every positive hit has an integer proper divisor. Every out-of-map value follows the original classifier. Soundness follows from the displayed generic guardedResidual_sound and independent proper-divisor test.'}
assert r['source_bytes']<=524288
(here/'proper-cache.json').write_text(json.dumps(r,indent=2)+'\n')
print({k:v for k,v in r.items() if k not in ['factor_counts','checked_entries','scope']},flush=True)

