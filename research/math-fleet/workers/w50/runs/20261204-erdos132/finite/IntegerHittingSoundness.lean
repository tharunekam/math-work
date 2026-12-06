import IntegerHittingDescent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

namespace Erdos132.IntegerHitting.Expr
open Polynomial

noncomputable def real (x : ℕ → ℝ) : Expr → ℝ
  | .lit c => c
  | .var i => x i
  | .add f g => f.real x+g.real x
  | .sub f g => f.real x-g.real x
  | .mul f g => f.real x*g.real x

theorem real_congr {x y : ℕ → ℝ} (f : Expr)
    (h : ∀ i, i < f.width → x i=y i) : f.real x=f.real y := by
  induction f with
  | lit => rfl
  | var i => exact h i (Nat.lt_succ_self i)
  | add f g hf hg =>
    exact congrArg₂ (·+·) (hf (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))))
      (hg (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))))
  | sub f g hf hg =>
    exact congrArg₂ (·-·) (hf (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))))
      (hg (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))))
  | mul f g hf hg =>
    exact congrArg₂ (·*·) (hf (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))))
      (hg (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))))

theorem cast_integer (f : Expr) (a : ℕ → ℤ) :
    ((f.integer a : ℤ) : ℝ) = f.real (fun i => (a i : ℝ)) := by
  induction f with
  | lit => rfl
  | var => rfl
  | add _ _ hf hg => simp only [integer,real,Int.cast_add,hf,hg]
  | sub _ _ hf hg => simp only [integer,real,Int.cast_sub,hf,hg]
  | mul _ _ hf hg => simp only [integer,real,Int.cast_mul,hf,hg]

noncomputable def univar (a : ℕ → ℝ) (j : ℕ) : Expr → Polynomial ℝ
  | .lit c => C (c : ℝ)
  | .var i => if i=j then X else C (a i)
  | .add f g => f.univar a j + g.univar a j
  | .sub f g => f.univar a j - g.univar a j
  | .mul f g => f.univar a j * g.univar a j

theorem eval_univar (f : Expr) (a : ℕ → ℝ) (j : ℕ) (z : ℝ) :
    (f.univar a j).eval z = f.real (fun i => if i=j then z else a i) := by
  induction f with
  | lit c => simp [univar,real]
  | var i => by_cases h : i=j <;> simp [univar,real,h]
  | add _ _ hf hg => simp only [univar,real,eval_add,hf,hg]
  | sub _ _ hf hg => simp only [univar,real,eval_sub,hf,hg]
  | mul _ _ hf hg => simp only [univar,real,eval_mul,hf,hg]

theorem degree_univar (f : Expr) (a : ℕ → ℝ) (j : ℕ) :
    (f.univar a j).natDegree ≤ f.degree := by
  induction f with
  | lit c => simp [univar,degree]
  | var i => by_cases h : i=j <;> simp [univar,degree,h]
  | add _ _ hf hg => exact (natDegree_add_le _ _).trans (max_le_max hf hg)
  | sub _ _ hf hg => exact (natDegree_sub_le _ _).trans (max_le_max hf hg)
  | mul _ _ hf hg => exact (natDegree_mul_le).trans (Nat.add_le_add hf hg)

/-- Degree-bounded integer circuits passing the separated-slot test vanish at
every real point, by interpolation one variable at a time. -/
theorem test_sound (f : Expr) (s : List ℕ) (ok : f.test s = true) (x : ℕ → ℝ) :
    f.real x=0 := by
  classical
  let seed : Fin (f.degree+1) → ℝ := fun t => t.val
  have seed_inj : Function.Injective seed := by
    intro u v h
    apply Fin.ext
    change (u.val : ℝ) = (v.val : ℝ) at h
    exact_mod_cast h
  have extend (j : ℕ) : ∀ a : ℕ → ℝ,
      (∀ i, j ≤ i → ∃ t, a i=seed t) → f.real a=0 := by
    induction j with
    | zero =>
      intro a grid
      choose t ht using fun i => grid i (Nat.zero_le i)
      have hz := f.integer_grid s ok (fun i => (t i).val) (fun i => Nat.le_of_lt_succ (t i).isLt)
      have lift := congrArg (fun z : ℤ => (z : ℝ)) hz
      rw [cast_integer,Int.cast_zero] at lift
      rw [←lift]
      apply real_congr
      intro i _
      simpa [seed] using ht i
    | succ j previous =>
      intro a grid
      have noPoly : f.univar a j = 0 := by
        apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ seed_inj
        · intro t
          rw [eval_univar]
          apply previous
          intro i hi
          by_cases h : i=j
          · exact ⟨t,if_pos h⟩
          · obtain ⟨u,hu⟩ := grid i (by omega)
            exact ⟨u,(if_neg h).trans hu⟩
        · simpa using Nat.lt_succ_of_le (degree_univar f a j)
      have hz := congrArg (fun p : Polynomial ℝ => p.eval (a j)) noPoly
      rw [eval_univar,eval_zero] at hz
      rw [←hz]
      apply real_congr
      intro i _
      by_cases h : i=j <;> simp [h]
  let a : ℕ → ℝ := fun i => if i<f.width then x i else 0
  rw [real_congr f (x:=x) (y:=a) (fun i hi => (if_pos hi).symm)]
  apply extend f.width
  intro i hi
  exact ⟨0,by simp [a,not_lt_of_ge hi,seed]⟩

theorem checked_sound (f : Expr) (ok : f.checked=true) (x : ℕ → ℝ) : f.real x=0 :=
  test_sound f f.slots ok x

end Erdos132.IntegerHitting.Expr
#print axioms Erdos132.IntegerHitting.Expr.checked_sound
