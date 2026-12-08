module
prelude
public import Lookup
public import Init.Data.List.Nat.Range
public import Init.Data.Nat.Lemmas
public import Init.Omega
@[expose] public section
namespace WitegFastLookup
open WitegFiniteAbundance

def trial (L d v : Nat) (permit : Nat → Bool) : Option (Nat × Nat) :=
  let p := 2 ^ slabExponent L v * v - 1
  if v < L ∧ L ≤ p ∧ p < 2*L ∧ permit p then some (p,d) else none

def scan (L w d : Nat) (permit : Nat → Bool) : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, v =>
    if L ≤ v ∧ 0 < w then [] else
      let rest := scan L w d permit fuel (v*w)
      match trial L d v permit with | none => rest | some hit => hit :: rest

theorem scan_eq (L w d : Nat) (permit : Nat → Bool) (fuel i : Nat) :
    scan L w d permit fuel (w^i*d) = (List.range' i fuel).filterMap
      (fun j => trial L d (w^j*d) permit) := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [scan]
    split
    · rename_i skip
      symm
      apply List.filterMap_eq_nil_iff.mpr
      intro j hj
      have hi := (List.mem_range'_1.mp hj).1
      have hle := Nat.mul_le_mul_right d (Nat.pow_le_pow_right skip.2 hi)
      have large := Nat.le_trans skip.1 hle
      simp [trial, Nat.not_lt.mpr large]
    · rw [List.range'_succ, List.filterMap_cons]
      have next : w^i*d*w = w^(i+1)*d := by
        simp only [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]
      rw [next, ih]
      cases trial L d (w^i*d) permit <;> rfl

def fast (L w : Nat) (tags : List Nat) (permit : Nat → Bool) : List (Nat × Nat) :=
  (tagProducts L tags).flatMap fun d => scan L w d permit (L.log2+1) d

@[csimp] theorem slabCandidates_eq_fast : @slabCandidates = @fast := by
  funext L w tags permit
  unfold slabCandidates fast
  congr 1
  funext d
  simpa only [List.range_eq_range', Nat.pow_zero, Nat.one_mul, trial] using
    (scan_eq L w d permit (L.log2+1) 0).symm
end WitegFastLookup
