module
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.Group.Int.Even
public import Mathlib.Tactic.Ring
public section

namespace Erdos132.GaussianDyadic

abbrev Site := ℤ × ℤ

def normSq (x y : Site) : ℤ := (x.1-y.1)^2+(x.2-y.2)^2

def digit (x : Site) : ℤ := (x.1+x.2)%2

def bit (x : Site) : Bool := decide (digit x=1)

/-- Coordinates of (z−digit(z))/(1+i), for z=x+iy. -/
def shift (x : Site) : Site := ((x.1+x.2)/2,(x.2-x.1+digit x)/2)

def address : ℕ → Site → List Bool
  | 0, _ => []
  | k+1, x => bit x :: address k (shift x)

def bitAt : ℕ → Site → Bool
  | 0, x => bit x
  | k+1, x => bitAt k (shift x)

private theorem digit_eq {x y : Site} : bit x=bit y ↔ digit x=digit y := by
  have hx : digit x=0 ∨ digit x=1 := by unfold digit; omega
  have hy : digit y=0 ∨ digit y=1 := by unfold digit; omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [bit,hx,hy]

private theorem sq_mod_two (z : ℤ) : z^2%2=z%2 := by
  have even : z^2%2=0 ↔ z%2=0 := by
    rw [←Int.even_iff,←Int.even_iff,Int.even_pow]
    simp
  omega

private theorem grade_zero {x y : Site} (diff : bit x≠bit y) : padicValInt 2 (normSq x y)=0 := by
  apply padicValInt.eq_zero_of_not_dvd
  rintro ⟨k,hk⟩
  have hn : digit x≠digit y := fun eq => diff (digit_eq.mpr eq)
  have ax := sq_mod_two (x.1-y.1)
  have ay := sq_mod_two (x.2-y.2)
  unfold digit at hn
  unfold normSq at hk
  change (x.1-y.1)^2+(x.2-y.2)^2=2*k at hk
  omega

private theorem norm_shift {x y : Site} (same : bit x=bit y) :
    normSq x y=normSq (shift x) (shift y)*2 := by
  have hx₁ : 2*(shift x).1=x.1+x.2-digit x := by dsimp [shift,digit]; omega
  have hx₂ : 2*(shift x).2=x.2-x.1+digit x := by dsimp [shift,digit]; omega
  have hy₁ : 2*(shift y).1=y.1+y.2-digit y := by dsimp [shift,digit]; omega
  have hy₂ : 2*(shift y).2=y.2-y.1+digit y := by dsimp [shift,digit]; omega
  have eqd := digit_eq.mp same
  have h₁ : x.1-y.1=((shift x).1-(shift y).1)-((shift x).2-(shift y).2) := by omega
  have h₂ : x.2-y.2=((shift x).1-(shift y).1)+((shift x).2-(shift y).2) := by omega
  unfold normSq
  rw [h₁,h₂]
  ring

/-- The 2-adic valuation of the squared distance between distinct Gaussian
integer sites is exactly the first bit at which the dyadic addresses diverge. -/
theorem grade_iff (k : ℕ) (x y : Site) (hne : normSq x y≠0) :
    padicValInt 2 (normSq x y)=k ↔ address k x=address k y ∧ bitAt k x≠bitAt k y := by
  induction k generalizing x y with
  | zero =>
    by_cases eq : bit x=bit y
    · have q := norm_shift eq
      have nz : normSq (shift x) (shift y) ≠ 0 := fun h => hne (by simp [q,h])
      have g : padicValInt 2 (normSq (shift x) (shift y)*2)=
          padicValInt 2 (normSq (shift x) (shift y))+1 :=
        padicValInt_mul_eq_succ (p := 2) (normSq (shift x) (shift y)) nz
      rw [q]
      simpa [address,bitAt,eq] using (show ¬padicValInt 2 (normSq (shift x) (shift y)*2)=0 by omega)
    · simp [address,bitAt,eq,grade_zero eq]
  | succ k ih =>
    by_cases eq : bit x=bit y
    · have q := norm_shift eq
      have nz : normSq (shift x) (shift y) ≠ 0 := fun h => hne (by simp [q,h])
      have g : padicValInt 2 (normSq (shift x) (shift y)*2)=
          padicValInt 2 (normSq (shift x) (shift y))+1 :=
        padicValInt_mul_eq_succ (p := 2) (normSq (shift x) (shift y)) nz
      simpa [address,bitAt,eq,q,g] using ih (shift x) (shift y) nz
    · simp [address,bitAt,eq,grade_zero eq]

end Erdos132.GaussianDyadic

#print axioms Erdos132.GaussianDyadic.grade_iff
