"""Build the Lean certificate from the exact 2048-row source fixture."""
import json,hashlib
from pathlib import Path
base=Path(__file__).resolve().parent
fixture=base.parent.parent/'coin/resume-root/signed-block-11-3.json'
b=fixture.read_bytes()
assert hashlib.sha256(b).hexdigest()=='bd11ab09d2506a02dba2ae36b77a9b27646f4269786816f0113b32edcd706296'
rows=json.loads(b)['witnesses'];assert len(rows)==2048
out=[]
out.append('''import Mathlib.Data.Nat.BitIndices
import Lean.Elab.Tactic.Omega

namespace OMA.CoinSignedBlocks489584

/-- Both integer masks use disjoint bit positions below 11, at most three each. -/
def MaskOK (p n : ℕ) : Prop :=
  p < 2048 ∧ n < 2048 ∧ p &&& n = 0 ∧
  p.bitIndices.length ≤ 3 ∧ n.bitIndices.length ≤ 3

instance (p n : ℕ) : Decidable (MaskOK p n) := by unfold MaskOK; infer_instance

def Encodes (r : ℕ) : Prop :=
  ∃ p n c : ℕ, MaskOK p n ∧ c ≤ 1 ∧ r+n=p+2048*c

private def checks : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | r, w :: ws =>
    decide (MaskOK w.1 w.2 ∧ (r+w.2=w.1 ∨ r+w.2=w.1+2048)) &&
      checks (r+1) ws

private theorem sound {rows : List (ℕ × ℕ)} {start r : ℕ}
    (hc : checks start rows = true)
    (hlo : start ≤ r) (hhi : r < start+rows.length) : Encodes r := by
  induction rows generalizing start with
  | nil => simp at hhi; omega
  | cons w ws ih =>
    simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases he : r = start
    · subst r
      rcases hc.1.2 with e | e
      · exact ⟨w.1, w.2, 0, hc.1.1, by decide, by simpa using e⟩
      · exact ⟨w.1, w.2, 1, hc.1.1, by decide, by simpa using e⟩
    · apply ih hc.2 (by omega)
      simp only [List.length_cons] at hhi
      omega

''')
# Rows are verified by kernel reduction in separately checked small groups.
width=16
for start in range(0,len(rows),width):
 chunk=rows[start:start+width];name='rows'+str(start)
 out.append('private def '+name+' : List (ℕ × ℕ) := ['+', '.join(f'({p},{n})' for p,n in chunk)+']\n')
 out.append(f'private theorem chk{start} : checks {start} {name} = true := by decide +kernel\n')
 out.append(f'private theorem box{start}_{start+width} {{r : ℕ}} (lo : {start} ≤ r) (hi : r < {start+width}) : Encodes r :=\n  sound chk{start} lo (by change r < {start+width}; exact hi)\n\n')
step=width
while step<len(rows):
 for lo in range(0,len(rows),2*step):
  mid=lo+step; top=mid+step
  out.append(f'private theorem box{lo}_{top} {{r : ℕ}} (lo : {lo} ≤ r) (hi : r < {top}) : Encodes r := by\n  by_cases h : r < {mid}\n  · exact box{lo}_{mid} lo h\n  · exact box{mid}_{top} (by omega) hi\n\n')
 step*=2
out.append('''/-- Every residue has a checked signed representation with a zero-or-one carry. -/
theorem encode_block {r : ℕ} (hr : r < 2048) : Encodes r :=
  box0_2048 (Nat.zero_le _) hr

/-- Interpret an arbitrary sequence of little-endian base-2048 blocks. -/
def value : List ℕ → ℕ
  | [] => 0
  | a :: rest => a + 2048 * value rest

/-- Concatenate as many checked blocks as necessary. The disjointness and
three-per-sign bounds hold separately in every block; the sole terminal
carry is either zero or one. -/
theorem encode_below (k x : ℕ) (hx : x ≤ 2048^k) :
    ∃ (blocks : List (ℕ × ℕ)) (c : ℕ),
      blocks.length=k ∧ (∀ w ∈ blocks, MaskOK w.1 w.2) ∧ c≤1 ∧
      x + value (blocks.map Prod.snd) =
        value (blocks.map Prod.fst) + 2048^k*c := by
  induction k generalizing x with
  | zero =>
    refine ⟨[],x,rfl,by simp,?_,?_⟩
    · simpa using hx
    · simp [value]
  | succ k ih =>
    have hr : x%2048 < 2048 := Nat.mod_lt _ (by decide)
    obtain ⟨p,n,b,hmask,hb,he⟩ := encode_block hr
    have hd := Nat.mod_add_div x 2048
    have hn : n < 2048 := hmask.2.1
    have hnext : x / 2048 + b ≤ 2048 ^ k := by
      rw [pow_succ] at hx
      omega
    obtain ⟨bs,c,hsize,hall,hc,heq⟩ := ih (x / 2048 + b) hnext
    refine ⟨(p,n)::bs,c,by simp [hsize],?_,hc,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with h | h
      · simpa [h] using hmask
      · exact hall w h
    · simp only [List.map_cons, value]
      calc
        x+(n+2048*value (bs.map Prod.snd)) =
            p+2048*(x/2048+b+value (bs.map Prod.snd)) := by omega
        _ = p+2048*(value (bs.map Prod.fst)+2048^k*c) := by rw [heq]
        _ = p+2048*value (bs.map Prod.fst)+2048^(k+1)*c := by
          rw [Nat.mul_add, pow_succ]
          ac_rfl

end OMA.CoinSignedBlocks489584

#print axioms OMA.CoinSignedBlocks489584.encode_block
#print axioms OMA.CoinSignedBlocks489584.encode_below
''')
(base/'SignedBlocks.lean').write_text(''.join(out))
