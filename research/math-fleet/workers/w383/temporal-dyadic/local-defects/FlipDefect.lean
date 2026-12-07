prelude
import PeriodTwoDefect

namespace Rule30FlipDefect
open Rule30PeriodTwoDefect (tick bit total Law)

def westPotential (u b e : Bool) : Nat :=
  bit u + 2*bit ((!u) && (!b) && e)

def defectPotential (u b e : Bool) : Nat :=
  2*westPotential u b e + bit b

def flipPotential (u b : Bool) : Nat :=
  2*bit (!u) + bit b

/-- The three one-step inequalities only use the five cells in the input row. -/
theorem step : ∀ l u b e r : Bool,
    let u' := tick l u b
    let b' := tick u b e
    let e' := tick b e r
    let E := bit (l ^^ b)
    let T := bit (b ^^ b')
    let U := bit (u ^^ u')
    (2*E+defectPotential u b e ≤ 3*T+defectPotential u' b' e') ∧
    (T+flipPotential u b ≤ 2*E+flipPotential u' b') ∧
    (U+westPotential u b e ≤ 2*T+westPotential u' b' e') := by decide

private theorem accumulate (a b : Nat) (f g h : Nat → Nat)
    (step : ∀ i, a*f i + h i ≤ b*g i + h (i+1)) (N : Nat) :
    a*total f N + h 0 ≤ b*total g N + h N := by
  induction N with
  | zero => simp only [total, Nat.mul_zero, Nat.zero_add, Nat.le_refl]
  | succ N ih =>
    have hs := step N
    simp only [total, Nat.mul_add]
    omega

/-- A spatial period-two discrepancy and temporal flip at the same site
have comparable counts, and the western neighbor can flip at most twice
per center flip, up to the displayed finite endpoint terms. -/
theorem interval (x : Nat → Int → Bool) (law : Law x) (a N : Nat) (z : Int) :
    let E := fun j : Nat => bit (x (a+j) (z-2) ^^ x (a+j) z)
    let T := fun j : Nat => bit (x (a+j) z ^^ x (a+j+1) z)
    let U := fun j : Nat => bit (x (a+j) (z-1) ^^ x (a+j+1) (z-1))
    (2*total E N ≤ 3*total T N+4) ∧ (total T N ≤ 2*total E N+3) ∧
      (total U N ≤ 2*total T N+2) := by
  let E := fun j : Nat => bit (x (a+j) (z-2) ^^ x (a+j) z)
  let T := fun j : Nat => bit (x (a+j) z ^^ x (a+j+1) z)
  let U := fun j : Nat => bit (x (a+j) (z-1) ^^ x (a+j+1) (z-1))
  let pd := fun j : Nat => defectPotential (x (a+j) (z-1)) (x (a+j) z) (x (a+j) (z+1))
  let pf := fun j : Nat => flipPotential (x (a+j) (z-1)) (x (a+j) z)
  let pw := fun j : Nat => westPotential (x (a+j) (z-1)) (x (a+j) z) (x (a+j) (z+1))
  have localStep (j : Nat) :
      (2*E j + pd j ≤ 3*T j + pd (j+1)) ∧
      (T j + pf j ≤ 2*E j + pf (j+1)) ∧
      (U j + pw j ≤ 2*T j + pw (j+1)) := by
    dsimp only [E,T,U,pd,pf,pw]
    rw [Nat.add_succ, law (a+j) (z-1), law (a+j) z, law (a+j) (z+1),
      show z-1-1=z-2 by omega, show z-1+1=z by omega, show z+1-1=z by omega]
    exact step _ _ _ _ _
  have b0 : ∀ u b e : Bool, defectPotential u b e ≤ 4 := by decide
  have b1 : ∀ u b : Bool, flipPotential u b ≤ 3 := by decide
  have b2 : ∀ u b e : Bool, westPotential u b e ≤ 2 := by decide
  have bd : pd N ≤ 4 := b0 _ _ _
  have bf : pf N ≤ 3 := b1 _ _
  have bw : pw N ≤ 2 := b2 _ _ _
  have d := accumulate 2 3 E T pd (fun j => (localStep j).1) N
  have f := accumulate 1 2 T E pf (fun j => by simpa only [Nat.one_mul] using (localStep j).2.1) N
  have w := accumulate 1 2 U T pw (fun j => by simpa only [Nat.one_mul] using (localStep j).2.2) N
  simp only [Nat.one_mul] at f w
  change (2*total E N ≤ 3*total T N+4) ∧ (total T N ≤ 2*total E N+3) ∧
    (total U N ≤ 2*total T N+2)
  omega

end Rule30FlipDefect
#print axioms Rule30FlipDefect.step
#print axioms Rule30FlipDefect.interval
