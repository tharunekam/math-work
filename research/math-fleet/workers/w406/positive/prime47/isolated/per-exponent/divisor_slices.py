"""Replace trial-primality decisions in the twelve finite-103 rows by nine proper factors.

Read the exact previously sliced source. Keep the registered proof, price witnesses,
row-by-row family, finite exponents, and budget statements unchanged. The soundness
lemma for proper divisors is the one used by W406's stock-accepted 127 reduction.
"""
import hashlib
import json
import math
import re
from pathlib import Path

folder = Path(__file__).resolve().parent
src = (folder / 'Sliced103.lean').read_text()
expected = 'bcf61802b9970097c59dbd00fc18d18cd08043ae5c85369521c6e151f92e46b2'
assert hashlib.sha256(src.encode()).hexdigest() == expected
pairs_text = (folder / 'ProperFactors.lean').read_text().split('private def proper')[0]
pairs = [tuple(map(int, p)) for p in re.findall(r'\((\d+),(\d+)\)', pairs_text)]
checked = sorted({q for q, _ in pairs})
ds = sorted({d for _, d in pairs})
assert len(pairs) == 236 and len(checked) == 51 and ds == [3,5,7,11,13,17,19,23,31]
assert all(1 < d < q and q % d == 0 for q,d in pairs)
coprime = [303,185,301,451,767,1207,1501,2047,3007]
assert all(q in checked for q in coprime)
assert all(math.gcd(q,r)==1 for i,q in enumerate(coprime) for r in coprime[i+1:])

support = r"""
private abbrev divisorBank : List ℕ := [3,5,7,11,13,17,19,23,31]
private abbrev composite (ds : List ℕ) (q : ℕ) : Bool :=
  ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)
private theorem soundFactor {ds : List ℕ} {q : ℕ} (h : composite ds q = true) : ¬q.Prime := by
  change (ds.any fun d => decide (1<d ∧ d<q ∧ q%d=0)) = true at h
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp h
  obtain ⟨big,small,divides⟩ : 1<d ∧ d<q ∧ q%d=0 := of_decide_eq_true hd
  intro prime
  have hdq : d ∣ q := Nat.dvd_of_mod_eq_zero divides
  rcases (Nat.dvd_prime prime).1 hdq with h | h <;> omega

private abbrev specialEvidence (b z H j : ℕ) (U : Finset ℕ) : Prop :=
  let q:=entry 1 j U
  1 ≤ j → min (b+1) z ≤ q → q ≤ max (z-1) H → q%2097152≠1
private abbrev priceEvidence (z H : ℕ) (cost : ℕ → ℚ) (rate : ℚ) (k j : ℕ) (U : Finset ℕ) : Prop :=
  let q:=entry k j U
  1 ≤ k → z ≤ q → q ≤ H → j≠0 ∨ U.Nonempty →
  composite divisorBank q = true ∨ 2/((q:ℚ)-1) ≤ (j:ℚ)*rate+∑f∈U,cost f
private abbrev edgeEvidence (l b c D : ℕ) (X : Finset ℕ) (z k j : ℕ) (U : Finset ℕ) : Prop :=
  let y:=entry k j U
  1 ≤ k → b<y → y<z → y∉({23,137,547}:Finset ℕ) →
  composite divisorBank y = true ∨ family l y (c-j) (D*2^k) (insert y (X \ U))

private theorem specialSlice (X : Finset ℕ) (b z H j : ℕ)
    (h : slice X (specialEvidence b z H j) (fun _ => inferInstance)) :
    ∀ U∈X.powerset, specialCase b z H j U := by
  intro U member
  have check := ofSlice _ _ _ h U member
  dsimp only [specialCase,specialEvidence] at check ⊢
  intro hj lo hi residue
  exact (check hj lo hi residue).elim

private theorem priceSlice (X : Finset ℕ) (z H : ℕ) (cost : ℕ → ℚ) (rate : ℚ) (k j : ℕ)
    (h : slice X (priceEvidence z H cost rate k j) (fun _ => inferInstance)) :
    ∀ U∈X.powerset, priceCase z H cost rate k j U := by
  intro U member
  have check := ofSlice _ _ _ h U member
  dsimp only [priceCase,priceEvidence] at check ⊢
  intro hk lo hi prime used
  rcases check hk lo hi used with bad | paid
  · exact (soundFactor bad prime).elim
  · exact paid

private theorem edgeSlice (S : Finset ℕ) (l b c D : ℕ) (X : Finset ℕ) (z k j : ℕ)
    (h : slice S (edgeEvidence l b c D X z k j) (fun _ => inferInstance)) :
    ∀ U∈S.powerset, edgeCase l b c D X z k j U := by
  intro U member
  have check := ofSlice _ _ _ h U member
  dsimp only [edgeCase,edgeEvidence] at check ⊢
  intro hk lo hi prime excluded
  rcases check hk lo hi excluded with bad | inside
  · exact (soundFactor bad prime).elim
  · exact inside

private theorem mersenneOf (z e : ℕ) (h : ∀ k : Fin e, let q := 2^k.val-1
    q < z ∨ composite divisorBank q = true ∨ q∈({23,137,547}:Finset ℕ)) :
    ∀ k : Fin e, let q := 2^k.val-1
    q < z ∨ ¬q.Prime ∨ q∈({23,137,547}:Finset ℕ) := by
  intro k
  rcases h k with small | bad | exception
  · exact Or.inl small
  · exact Or.inr (Or.inl (soundFactor bad))
  · exact Or.inr (Or.inr exception)
"""

sep = src.index('private abbrev xs0')
src = src[:sep] + support + '\n' + src[sep:]
rows = src.splitlines()
def change_declaration(line):
    if line.startswith('private noncomputable def cert'):
        return re.sub(r'\((special|price|edge)Case ',r'(\1Evidence ',line)
    return line
src = '\n'.join(map(change_declaration,rows)) + '\n'
src,count = re.subn(r'\(ofSlice (xs\d+) \((special|price|edge)Case ([^()]+)\) \(fun _ => inferInstance\) (cert\w+\.down)\)',
    r'(\2Slice \1 \3 \4)',src)
assert count == 281
def fix_mersenne(m):
    z,_,e = m.groups()
    terms = m.group(0).rsplit('by decide +kernel',1)
    return ('mersenneOf '+z+' '+e+' (by decide +kernel)').join(terms)
src,n = re.subn(r'refine Or.inr ⟨(\d+),(\d+),(\d+),cost\d+,rate\d+,\n(?:    by decide \+kernel,\n){5}    by decide \+kernel',fix_mersenne,src)
assert n == 12
terms = re.findall(r'private noncomputable def cert[^\n]+',src)
assert len(terms)==281 and all('Evidence' in t and 'Case' not in t for t in terms)
out = folder / 'DivisorSlices103.lean'
out.write_text(src)
b=src.encode()
receipt = {'base_sha256':expected,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
    'git_blob':hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest(),
    'rows':n,'exponent_slices':count,'proper_divisor_occurrences':len(pairs),
    'distinct_composites':checked,'divisors':ds,'pairwise_coprime_obligations':coprime,
    'minimality_reason':'A proper divisor >1 covers at most one member of the pairwise coprime subfamily. The displayed nine divisors cover every listed occurrence.',
    'remaining':'Native canonical stock verification of the exact source. The registered sliced source stays the active official run.'}
(folder/'divisor-slices.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(receipt['git_blob'],len(b),count)

