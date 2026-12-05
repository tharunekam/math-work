import Rule30EvenClockLucas
import Rule30DyadicAncestors

/-! Adjacent characteristic windows compare a center bit with a cell on its
moving-right diagonal. At a common dyadic return the terminal cell is white. -/

namespace W51.EvenClockPair

open W51.WestClockPivots

private theorem xor_exchange (a b c d : Bool) :
    xor a d = xor c b → xor a b = xor c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_complements (a b : Bool) : xor (!a) (!b) = xor a b := by
  cases a <;> cases b <;> rfl

/-- Removing the first symbol of a parity window and appending a last
symbol changes the parity by the XOR of its two endpoints. -/
theorem xorRange_shift (f : ℕ → Bool) (s m : ℕ) :
    xor (xorRange f s m) (xorRange f (s+1) m) = xor (f s) (f (s+m)) := by
  have split := xorRange_add f s 1 m
  rw [Nat.add_comm 1 m] at split
  change xor (xorRange f s m) (f (s+m)) =
    xor (xor false (f s)) (xorRange f (s+1) m) at split
  have clean : xor false (f s) = f s := by cases f s <;> rfl
  rw [clean] at split
  exact xor_exchange _ _ _ _ split

/-- Two shifted moving-left observation windows on the same genuine
moving-right diagonal through the center at age t. -/
def pairedRay (t m : ℕ) : Bool :=
  xor (whiteParity (W51.WestClockPivots.singleton ((t : ℤ)-2) 0) t m)
    (whiteParity (W51.WestClockPivots.singleton (t : ℤ) 0) (t+1) m)

/-- Exact transport for any physical duration, including zero. -/
theorem pairedRay_endpoints (t m : ℕ) : pairedRay t m =
    xor (Rule30.centerColumn t) (rightTrace (t : ℤ) (t+m)) := by
  have a := singleton_ray ((t : ℤ)-2) 0 t m
  have b := singleton_ray (t : ℤ) 0 (t+1) m
  rw [show ((0 : ℕ) : ℤ)-((t : ℤ)-2)+2*(t : ℤ)-2 = (t : ℤ) by omega,
    Nat.zero_add] at a
  rw [show ((0 : ℕ) : ℤ)-(t : ℤ)+2*((t+1 : ℕ) : ℤ)-2 = (t : ℤ) by omega,
    Nat.zero_add] at b
  rw [pairedRay, a, b, xorRange_shift, xor_complements]
  simp only [rightTrace, sub_self, Rule30.centerColumn]

/-- A dyadic return beyond the sampled depth removes the terminal cell. -/
theorem pairedRay_dyadic (t k : ℕ) (positive : 0<t) (depth : t≤k) :
    pairedRay t (2^k-t) = Rule30.centerColumn t := by
  have grows : k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      have hp : 0 < 2^k := by positivity
      rw [Nat.pow_succ]
      omega
  have white := W51.DyadicAncestors.returned_positive k t positive depth
  change rightTrace (t : ℤ) (2^k) = false at white
  rw [pairedRay_endpoints, show t+(2^k-t)=2^k by omega, white]
  cases Rule30.centerColumn t <;> rfl

/-- One dyadic horizon compares two ages without comparing their terminal bits. -/
theorem common_horizon_mismatch (t p k : ℕ) (positive : 0<t) (depth : t+p≤k) :
    (pairedRay t (2^k-t) ≠ pairedRay (t+p) (2^k-(t+p))) ↔
      Rule30.centerColumn t ≠ Rule30.centerColumn (t+p) := by
  rw [pairedRay_dyadic t k positive (by omega), pairedRay_dyadic (t+p) k (by omega) depth]

end W51.EvenClockPair
