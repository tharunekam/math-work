import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Erdos132.IrrationalGramRelations

/-- Two rational relations among a,b,c are proportional if their common
real coefficient vector is not projectively rational. The first coordinate of
the coefficient vector is the chosen nonzero reference. -/
theorem proportional {a b c : ℝ} (ha : a≠0)
    (irrational : ¬∃ B C : ℚ, b=a*(B:ℝ) ∧ c=a*(C:ℝ))
    {u v w U V W : ℚ} (nonzero : u≠0 ∨ v≠0 ∨ w≠0)
    (first : a*(u:ℝ)+b*(v:ℝ)+c*(w:ℝ)=0)
    (second : a*(U:ℝ)+b*(V:ℝ)+c*(W:ℝ)=0) :
    ∃ t : ℚ, t*u=U ∧ t*v=V ∧ t*w=W := by
  let A : ℚ := v*W-w*V
  let B : ℚ := w*U-u*W
  let C : ℚ := u*V-v*U
  have bA : b*(A:ℝ)=a*(B:ℝ) := by
    dsimp [A,B]
    push_cast
    linear_combination (W:ℝ)*first-(w:ℝ)*second
  have cA : c*(A:ℝ)=a*(C:ℝ) := by
    dsimp [A,C]
    push_cast
    linear_combination (v:ℝ)*second-(V:ℝ)*first
  have zeroA : A=0 := by
    by_contra nonA
    have Ar : (A:ℝ)≠0 := by exact_mod_cast nonA
    apply irrational
    refine ⟨B/A,C/A,?_,?_⟩
    · calc
        b = (a*(B:ℝ))/(A:ℝ) := (eq_div_iff Ar).mpr bA
        _ = a*((B/A:ℚ):ℝ) := by push_cast; ring
    · calc
        c = (a*(C:ℝ))/(A:ℝ) := (eq_div_iff Ar).mpr cA
        _ = a*((C/A:ℚ):ℝ) := by push_cast; ring
  have zeroB : B=0 := by
    have h : a*(B:ℝ)=0 := bA.symm.trans (by rw [zeroA]; simp)
    exact_mod_cast (mul_eq_zero.mp h).resolve_left ha
  have zeroC : C=0 := by
    have h : a*(C:ℝ)=0 := cA.symm.trans (by rw [zeroA]; simp)
    exact_mod_cast (mul_eq_zero.mp h).resolve_left ha
  dsimp [A] at zeroA
  dsimp [B] at zeroB
  dsimp [C] at zeroC
  rcases nonzero with hu|hv|hw
  · refine ⟨U/u,?_,?_,?_⟩ <;> field_simp [hu] <;> nlinarith only [zeroA,zeroB,zeroC]
  · refine ⟨V/v,?_,?_,?_⟩ <;> field_simp [hv] <;> nlinarith only [zeroA,zeroB,zeroC]
  · refine ⟨W/w,?_,?_,?_⟩ <;> field_simp [hw] <;> nlinarith only [zeroA,zeroB,zeroC]

end Erdos132.IrrationalGramRelations

#print axioms Erdos132.IrrationalGramRelations.proportional
