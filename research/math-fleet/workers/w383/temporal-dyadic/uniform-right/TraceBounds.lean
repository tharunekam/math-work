prelude
import LeftDecoder
import Init.Data.Nat.Bitwise

namespace Rule30TraceBounds
open Rule30PeriodTwoDefect (tick bit)

/-- Letter 0 is a white center with eastern white, letter 1 a white center
with eastern black, and letter 2 a black center with either eastern bit. -/
def compatible (q i : Nat) : Bool := (q == 2) || ((i%2) == q)

def eastStep (q i : Nat) (far : Bool) : Nat :=
  let b := q == 2
  let u := i.testBit 0
  let v := i.testBit 1
  let w := i.testBit 2
  bit (tick b u v) + 2*bit (tick u v w) + 4*bit (tick v w far)

def advance (S q : Nat) : Nat :=
  (List.range 8).foldl (fun mask i =>
    if S.testBit i && compatible q i then
      mask ||| (2^(eastStep q i false) ||| 2^(eastStep q i true))
    else mask) 0

def low : Array Nat := #[0,137,43,220,43,145,85,256,53,190,84,256,256,256,256,256,79,137,220,220,79,179,256,256,190,190,256,256,256,256,256,256,48,220,48,220,85,256,85,256,53,256,84,256,256,256,256,256,220,220,220,220,256,256,256,256,256,256,256,256,256,256,256,256,43,145,85,256,43,145,85,256,96,232,256,256,256,256,256,256,79,179,256,256,79,179,256,256,232,232,256,256,256,256,256,256,85,256,85,256,85,256,85,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,53,190,84,220,88,256,121,256,53,190,84,256,256,256,256,256,190,190,220,220,256,256,256,256,190,190,256,256,256,256,256,256,53,220,84,220,121,256,121,256,53,256,84,256,256,256,256,256,220,220,220,220,256,256,256,256,256,256,256,256,256,256,256,256,88,232,121,256,88,256,121,256,96,232,256,256,256,256,256,256,232,232,256,256,256,256,256,256,232,232,256,256,256,256,256,256,121,256,121,256,121,256,121,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256]
def high : Array Nat := #[0,68,38,121,38,68,67,128,59,112,73,128,128,128,128,128,63,68,121,121,63,83,128,128,112,112,128,128,128,128,128,128,56,121,56,121,67,128,67,128,59,128,73,128,128,128,128,128,121,121,121,121,128,128,128,128,128,128,128,128,128,128,128,128,38,68,67,128,38,68,67,128,81,125,128,128,128,128,128,128,63,83,128,128,63,83,128,128,125,125,128,128,128,128,128,128,67,128,67,128,67,128,67,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,59,112,73,121,67,128,84,128,59,112,73,128,128,128,128,128,112,112,121,121,128,128,128,128,112,112,128,128,128,128,128,128,59,121,73,121,84,128,84,128,59,128,73,128,128,128,128,128,121,121,121,121,128,128,128,128,128,128,128,128,128,128,128,128,67,125,84,128,67,128,84,128,81,125,128,128,128,128,128,128,125,125,128,128,128,128,128,128,125,125,128,128,128,128,128,128,84,128,84,128,84,128,84,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128]
def value (v : Array Nat) (S : Nat) : Nat := (v[S]?).getD 0

def weightedStep (a b : Nat) (v : Nat → Nat) (S : Nat) : Nat :=
  b*(v (advance S 0)+v (advance S 1))+a*v (advance S 2)

def mass (a b : Nat) : Nat → Nat → Nat
  | 0, S => if S=0 then 0 else 1
  | n+1, S => weightedStep a b (mass a b n) S

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem finite_bounds : ∀ S : Fin 256,
    (advance S.val 0 < 256 ∧ advance S.val 1 < 256 ∧ advance S.val 2 < 256) ∧
    ((if S.val=0 then 0 else 1) ≤ value low S.val ∧
      (if S.val=0 then 0 else 1) ≤ value high S.val) ∧
    (10*weightedStep 1 5 (value low) S.val ≤ 72*value low S.val ∧
      10*weightedStep 4 1 (value high) S.val ≤ 56*value high S.val) := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem successor_contains : ∀ (S : Fin 256) (q : Fin 3) (i : Fin 8) (r : Bool),
    S.val.testBit i.val = true → compatible q.val i.val = true →
      (advance S.val q.val).testBit (eastStep q.val i.val r) = true := by decide

private theorem bounded_mass (a b Q M : Nat) (v : Nat → Nat)
    (start : ∀ S : Nat, S<256 → (if S=0 then 0 else 1) ≤ v S)
    (step : ∀ S : Nat, S<256 → Q*weightedStep a b v S ≤ M*v S)
    (n S : Nat) (hs : S<256) : Q^n*mass a b n S ≤ M^n*v S := by
  induction n generalizing S with
  | zero => simpa only [Nat.pow_zero, Nat.one_mul, mass] using start S hs
  | succ n ih =>
    obtain ⟨s0,s1,s2⟩ := (finite_bounds ⟨S,hs⟩).1
    let z := mass a b n
    have i0 := ih (advance S 0) s0
    have i1 := ih (advance S 1) s1
    have i2 := ih (advance S 2) s2
    calc
      Q^(n+1)*mass a b (n+1) S =
          Q*(b*(Q^n*z (advance S 0)+Q^n*z (advance S 1))+a*(Q^n*z (advance S 2))) := by
        simp only [mass, weightedStep, Nat.pow_succ, Nat.mul_add, z]
        ac_rfl
      _ ≤ Q*(b*(M^n*v (advance S 0)+M^n*v (advance S 1))+a*(M^n*v (advance S 2))) :=
        Nat.mul_le_mul_left Q (Nat.add_le_add
          (Nat.mul_le_mul_left b (Nat.add_le_add i0 i1)) (Nat.mul_le_mul_left a i2))
      _ = M^n*(Q*weightedStep a b v S) := by
        simp only [weightedStep, Nat.mul_add]
        ac_rfl
      _ ≤ M^n*(M*v S) := Nat.mul_le_mul_left _ (step S hs)
      _ = M^(n+1)*v S := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- Weighted counts of all effective words in the entire, controlled,
three-column language satisfy these estimates at every horizon. -/
theorem all_lengths (n : Nat) :
    (10^n*mass 1 5 n 255 ≤ 72^n*value low 255) ∧
      (10^n*mass 4 1 n 255 ≤ 56^n*value high 255) :=
  ⟨bounded_mass 1 5 10 72 (value low)
     (fun S hs => (finite_bounds ⟨S,hs⟩).2.1.1)
     (fun S hs => (finite_bounds ⟨S,hs⟩).2.2.1) n 255 (by decide),
   bounded_mass 4 1 10 56 (value high)
     (fun S hs => (finite_bounds ⟨S,hs⟩).2.1.2)
     (fun S hs => (finite_bounds ⟨S,hs⟩).2.2.2) n 255 (by decide)⟩

theorem strict_rates : 72^5 < 20^5 * 1^1 * 5^4 ∧ 56^4 < 20^4 * 4^3 * 1^1 := by decide

end Rule30TraceBounds
#print axioms Rule30TraceBounds.finite_bounds
#print axioms Rule30TraceBounds.successor_contains
#print axioms Rule30TraceBounds.all_lengths
#print axioms Rule30TraceBounds.strict_rates
