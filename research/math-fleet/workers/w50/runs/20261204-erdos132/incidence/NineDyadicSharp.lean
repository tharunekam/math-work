import NineDyadicSharpData
import PlanarGram
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.NineDyadicSharp
open Erdos132.PlanarGram Erdos132.NineDyadicSharpData
noncomputable section

def value (r : ℝ) (q : Coeff) : ℝ := (q.1:ℝ)+(q.2:ℝ)*r

def site (r : ℝ) (i : Fin 9) : Plane :=
  let q := coordinates[i.val]!
  !₂[value r q.1/2,value r q.2/2]

private theorem eval_sub (r : ℝ) (a b : Coeff) :
    value r (subtract a b)=value r a-value r b := by
  simp only [value,subtract,Int.cast_sub]
  ring

private theorem eval_add (r : ℝ) (a b : Coeff) :
    value r (add a b)=value r a+value r b := by
  simp only [value,add,Int.cast_add]
  ring

private theorem eval_square {r : ℝ} (hr : r^2=3) (a : Coeff) :
    value r (square a)=(value r a)^2 := by
  simp only [value,square,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  calc
    _ = (a.1:ℝ)^2 + 2*(a.1:ℝ)*(a.2:ℝ)*r + (a.2:ℝ)^2*r^2 := by rw [hr]; ring
    _ = _ := by ring

theorem distance_table {r : ℝ} (hr : r^2=3) (i j : Fin 9) :
    4*sqDist (site r i) (site r j)=value r (signature i j) := by
  rw [sqDist_coords]
  let a := coordinates[i.val]!
  let b := coordinates[j.val]!
  change 4*((value r a.1/2-value r b.1/2)^2+(value r a.2/2-value r b.2/2)^2) =
    value r (add (square (subtract a.1 b.1)) (square (subtract a.2 b.2)))
  rw [eval_add,eval_square hr,eval_square hr,eval_sub,eval_sub]
  ring

def seed : ℝ := 5-2*Real.sqrt 3

theorem seed_irrational : Irrational seed := by
  have r : Irrational (Real.sqrt (3:ℕ)) := irrational_sqrt_natCast_iff.mpr (by decide)
  have r' : Irrational (2*Real.sqrt 3) := by simpa using r.natCast_mul (by decide : (2:ℕ)≠0)
  simpa [seed] using r'.natCast_sub 5

theorem seed_positive : 0<seed := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have u := Real.sqrt_nonneg (3:ℝ)
  have lt : Real.sqrt 3<2 := by nlinarith only [h,u]
  dsimp only [seed]
  linarith

private theorem lower_value : value (Real.sqrt 3) lower = 4*seed := by
  norm_num [value,lower,seed] <;> ring

private theorem upper_value : value (Real.sqrt 3) upper = 4*(4*seed) := by
  norm_num [value,upper,seed] <;> ring

theorem injective : Function.Injective (site (Real.sqrt 3)) := by
  intro i j equal
  by_contra ne
  have metric := distance_table (Real.sq_sqrt (by norm_num : (0:ℝ)≤3)) i j
  rw [equal] at metric
  have z : sqDist (site (Real.sqrt 3) j) (site (Real.sqrt 3) j)=0 := by
    rw [sqDist_coords]
    simp
  rw [z, mul_zero] at metric
  rcases all_pairs i j ne with h | h | h
  · have pos : 0 < ((signature i j).1:ℝ) := by exact_mod_cast h.2
    simp only [value,h.1,Int.cast_zero,zero_mul,add_zero] at metric
    linarith
  · rw [h,lower_value] at metric
    linarith only [metric,seed_positive]
  · rw [h,upper_value] at metric
    linarith only [metric,seed_positive]

theorem three_categories {i j : Fin 9} (ne : i≠j) :
    (∃ q : ℚ, sqDist (site (Real.sqrt 3) i) (site (Real.sqrt 3) j)=(q:ℝ)) ∨
    sqDist (site (Real.sqrt 3) i) (site (Real.sqrt 3) j)=seed ∨
    sqDist (site (Real.sqrt 3) i) (site (Real.sqrt 3) j)=4*seed := by
  have metric := distance_table (Real.sq_sqrt (by norm_num : (0:ℝ)≤3)) i j
  rcases all_pairs i j ne with h|h|h
  · left
    refine ⟨((signature i j).1:ℚ)/4,?_⟩
    simp only [value,h.1,Int.cast_zero,zero_mul,add_zero] at metric
    push_cast
    linarith
  · right; left
    rw [h,lower_value] at metric
    linarith
  · right; right
    rw [h,upper_value] at metric
    linarith

/-- Over the chosen real quadratic embedding, distinct coefficient pairs
give distinct values, so counting the integer table is an exact Euclidean census. -/
theorem eval_injective : Function.Injective (value (Real.sqrt 3)) := by
  have irr : Irrational (Real.sqrt (3:ℕ)) := irrational_sqrt_natCast_iff.mpr (by decide)
  intro a b eq
  have eq' : ((a.2-b.2:ℤ):ℝ)*Real.sqrt 3 = ((b.1-a.1:ℤ):ℝ) := by
    dsimp only [value] at eq
    push_cast
    linarith only [eq]
  have same : a.2=b.2 := by
    by_contra h
    have nz : ((a.2-b.2:ℤ):ℝ)≠0 := by exact_mod_cast sub_ne_zero.mpr h
    apply irr
    refine ⟨((b.1-a.1:ℤ):ℚ)/((a.2-b.2:ℤ):ℚ),?_⟩
    push_cast
    apply (div_eq_iff nz).mpr
    linarith only [eq']
  apply Prod.ext
  · have ae : (a.1:ℝ)=(b.1:ℝ) := by
      dsimp only [value] at eq
      rw [same] at eq
      linarith only [eq]
    exact_mod_cast ae
  · exact same

theorem marked_iff (i j : Fin 9) :
    (sqDist (site (Real.sqrt 3) i) (site (Real.sqrt 3) j)=seed ↔ signature i j=lower) ∧
    (sqDist (site (Real.sqrt 3) i) (site (Real.sqrt 3) j)=4*seed ↔ signature i j=upper) := by
  have metric := distance_table (Real.sq_sqrt (by norm_num : (0:ℝ)≤3)) i j
  constructor
  · constructor
    · intro h
      apply eval_injective
      rw [←metric,h,lower_value]
    · intro h
      rw [h,lower_value] at metric
      linarith
  · constructor
    · intro h
      apply eval_injective
      rw [←metric,h,upper_value]
    · intro h
      rw [h,upper_value] at metric
      linarith

def occurrences (d : ℝ) : Nat := by
  classical
  exact countOn (fun i j => decide (sqDist (site (Real.sqrt 3) i) (site (Real.sqrt 3) j)=d))

theorem four_each : occurrences seed=4 ∧ occurrences (4*seed)=4 := by
  classical
  constructor
  · unfold occurrences
    simpa only [(marked_iff _ _).1] using selected_counts.1
  · unfold occurrences
    simpa only [(marked_iff _ _).2] using selected_counts.2

end
end Erdos132.NineDyadicSharp
#print axioms Erdos132.NineDyadicSharp.distance_table
#print axioms Erdos132.NineDyadicSharp.seed_irrational
#print axioms Erdos132.NineDyadicSharp.seed_positive
#print axioms Erdos132.NineDyadicSharp.injective
#print axioms Erdos132.NineDyadicSharp.three_categories
#print axioms Erdos132.NineDyadicSharp.eval_injective
#print axioms Erdos132.NineDyadicSharp.marked_iff
#print axioms Erdos132.NineDyadicSharp.four_each
