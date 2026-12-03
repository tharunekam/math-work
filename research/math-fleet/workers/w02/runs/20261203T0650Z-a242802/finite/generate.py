from pathlib import Path
import json
import argparse

ap = argparse.ArgumentParser()
ap.add_argument('--test', action='store_true')
args = ap.parse_args()
folder = Path(__file__).resolve().parent
base = folder.parent
witnesses = json.loads((base / 'witnesses.json').read_text())
offsets = [r['k'] for r in json.loads((base / 'offset-facts.json').read_text())]
for i, row in enumerate(witnesses, start=4):
    assert i == row['n'] == row['p'] + row['k'] and row['k'] in offsets

core = '''
namespace A242802Certificate

/-- Trial division through 55 suffices for all positive primes used below. -/
private def trialPrime (p : Nat) : Bool :=
  decide (2 ≤ p ∧ p < 56 * 56) &&
    (List.range 54).all (fun i => decide (p < (i + 2) * (i + 2) ∨ p % (i + 2) ≠ 0))

private theorem trialPrime_sound {p : Nat} (h : trialPrime p = true) : p.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨lower, upper⟩, trials⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨lower, ?_⟩
  intro d hd hs divides
  have bound : p.sqrt < 56 := Nat.sqrt_lt.mpr upper
  have test := trials (d - 2) (List.mem_range.mpr (by omega))
  rw [show d - 2 + 2 = d by omega] at test
  rcases test with above | rem
  · exact (Nat.not_lt_of_ge (Nat.le_sqrt.mp hs)) above
  · exact rem (Nat.mod_eq_zero_of_dvd divides)

private def checkBlock : Nat → List Nat → Bool
  | _, [] => true
  | first, k :: ks =>
    decide (k ∈ goodOffsets) && decide (k ≤ first) &&
      trialPrime (first - k) && checkBlock (first + 1) ks

private theorem extractBlock (ks : List Nat) (first n : Nat)
    (valid : checkBlock first ks = true)
    (lower : first ≤ n) (upper : n < first + ks.length) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k := by
  induction ks generalizing first with
  | nil => simp at upper; omega
  | cons k ks ih =>
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at valid
    rcases valid with ⟨⟨⟨member, le⟩, prime⟩, tail⟩
    by_cases eq : first = n
    · exact ⟨first - k, k, trialPrime_sound prime, member, by omega⟩
    · apply ih (first + 1) tail (by omega)
      simp only [List.length_cons] at upper
      omega
'''
parts=[core]
size=64
if args.test:
    witnesses=witnesses[:size]
for i in range(0,len(witnesses),size):
    block = [r['k'] for r in witnesses[i:i+size]]
    start=i+4
    end=start+len(block)
    parts.extend([f'private def offsets{start} : List Nat := {block}\n',
       f'''private theorem block{start} (n : Nat) (hl : {start} ≤ n) (hu : n < {end}) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets{start} {start} n (by decide) hl hu
'''])
bounds=[i+4 for i in range(0,len(witnesses),size)]
parts.append(f'''theorem cover (n : Nat) (hlo : 3 < n) (hhi : n ≤ {len(witnesses)+3}) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k := by
''')
def split(xs, indent):
    if len(xs)==1:
        return indent+f'exact block{xs[0]} n (by omega) (by omega)\n'
    mid=len(xs)//2
    return indent+f'by_cases h{xs[mid]} : n < {xs[mid]}\n'+indent+'·\n'+split(xs[:mid],indent+'  ')+indent+'·\n'+split(xs[mid:],indent+'  ')
parts.extend([split(bounds,'  '),'\nend A242802Certificate\n'])
body='\n'.join(parts)
if not args.test:
    (base/'FiniteCertificates.lean').write_text(body)
imports='import Mathlib.Data.Nat.Prime.Basic\n'
stub=f'namespace A242802Certificate\ndef goodOffsets : List Nat := {offsets}\nend A242802Certificate\n'
(folder/('Test.lean' if args.test else 'Standalone.lean')).write_text(imports+stub+body)
