module
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public section

namespace Erdos132.AlternatingDyadic

abbrev Site := ℤ × ℤ

/-- Binary forms with one odd coefficient and one coefficient twice an odd integer. -/
def form (u v : ℤ) (x y : Site) : ℤ :=
  (2*u+1)*(x.1-y.1)^2 + 2*(2*v+1)*(x.2-y.2)^2

def bit (x : Site) : Bool := decide (x.1%2=1)
def shift (x : Site) : Site := (x.2, x.1/2)

def address : ℕ → Site → List Bool
  | 0, _ => []
  | k+1, x => bit x :: address k (shift x)

def bitAt : ℕ → Site → Bool
  | 0, x => bit x
  | k+1, x => bitAt k (shift x)

private theorem bit_eq {x y : Site} : bit x=bit y ↔ x.1%2=y.1%2 := by
  have a : x.1%2=0 ∨ x.1%2=1 := by omega
  have b : y.1%2=0 ∨ y.1%2=1 := by omega
  rcases a with a|a <;> rcases b with b|b <;> simp [bit,a,b]

private theorem sq_mod_two (z : ℤ) : z^2%2=z%2 := by
  have even : z^2%2=0 ↔ z%2=0 := by
    rw [←Int.even_iff,←Int.even_iff,Int.even_pow]
    simp
  omega

private theorem grade_zero (u v : ℤ) {x y : Site} (diff : bit x≠bit y) :
    padicValInt 2 (form u v x y)=0 := by
  apply padicValInt.eq_zero_of_not_dvd
  rintro ⟨k,hk⟩
  have hn : x.1%2≠y.1%2 := fun eq => diff (bit_eq.mpr eq)
  have sq := sq_mod_two (x.1-y.1)
  have hh : (x.1-y.1)^2 = 2*(k-u*(x.1-y.1)^2-(2*v+1)*(x.2-y.2)^2) := by
    change (2*u+1)*(x.1-y.1)^2+2*(2*v+1)*(x.2-y.2)^2 = 2*k at hk
    linear_combination hk
  omega

private theorem norm_shift (u v : ℤ) {x y : Site} (same : bit x=bit y) :
    form u v x y = form v u (shift x) (shift y)*2 := by
  have eq := bit_eq.mp same
  have dx : x.1-y.1 = 2*(x.1/2-y.1/2) := by omega
  simp only [form,shift]
  rw [dx]
  ring

/-- The first unequal coordinate bit determines the 2-adic order of this form.
Every step exchanges the two odd coefficients. -/
theorem grade_iff (k : ℕ) (u v : ℤ) (x y : Site) (hne : form u v x y≠0) :
    padicValInt 2 (form u v x y)=k ↔ address k x=address k y ∧ bitAt k x≠bitAt k y := by
  induction k generalizing u v x y with
  | zero =>
    by_cases eq : bit x=bit y
    · have q := norm_shift u v eq
      have nz : form v u (shift x) (shift y) ≠ 0 := fun h => hne (by simp [q,h])
      have g : padicValInt 2 (form v u (shift x) (shift y)*2)=
          padicValInt 2 (form v u (shift x) (shift y))+1 :=
        padicValInt_mul_eq_succ (p := 2) (form v u (shift x) (shift y)) nz
      rw [q]
      simpa [address,bitAt,eq] using (show ¬padicValInt 2 (form v u (shift x) (shift y)*2)=0 by omega)
    · simp [address,bitAt,eq,grade_zero u v eq]
  | succ k ih =>
    by_cases eq : bit x=bit y
    · have q := norm_shift u v eq
      have nz : form v u (shift x) (shift y) ≠ 0 := fun h => hne (by simp [q,h])
      have g : padicValInt 2 (form v u (shift x) (shift y)*2)=
          padicValInt 2 (form v u (shift x) (shift y))+1 :=
        padicValInt_mul_eq_succ (p := 2) (form v u (shift x) (shift y)) nz
      simpa [address,bitAt,eq,q,g] using ih v u (shift x) (shift y) nz
    · simp [address,bitAt,eq,grade_zero u v eq]

end Erdos132.AlternatingDyadic

#print axioms Erdos132.AlternatingDyadic.grade_iff
