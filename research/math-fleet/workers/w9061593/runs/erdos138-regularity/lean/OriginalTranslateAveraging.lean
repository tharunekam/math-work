import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- Each possible grid start occurs equally often under translated grids.
Taking the maximizing shift preserves the actual total score on disjoint blocks. -/
theorem some_grid_retains_total_score {G I : Type*} [Fintype G] [Nonempty G]
    (J : Finset I) (shift : I → Equiv.Perm G) (score : G → ℝ) :
    ∃ b : G, (J.card:ℝ)*(∑ x,score x) ≤
      (Fintype.card G:ℝ)*(∑ j ∈ J,score (shift j b)) := by
  classical
  let v : G → ℝ := fun b => ∑ j ∈ J,score (shift j b)
  obtain ⟨b,_,largest⟩ := Finset.exists_max_image (univ : Finset G) v univ_nonempty
  refine ⟨b,?_⟩
  have double : (∑ x:G,v x)=(J.card:ℝ)*(∑ x,score x) := by
    calc
      _ = ∑ j ∈ J, ∑ x:G,score (shift j x) := by unfold v;rw [Finset.sum_comm]
      _ = ∑ _j ∈ J, ∑ x:G,score x :=
        Finset.sum_congr rfl (fun j _ => Equiv.sum_comp (shift j) score)
      _ = _ := by simp
  calc
    _ = ∑ x:G,v x := double.symm
    _ ≤ ∑ _x:G,v b := Finset.sum_le_sum (fun x hx => largest x hx)
    _ = _ := by simp [v]

/-- Some translated copy of any fixed finite list of shifts retains the
full ambient density of the actual marked set, counting original marks. -/
theorem original_translate_retains_density {G J : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype J] (A : Finset G) (offset : J → G)
    {d : ℝ} (mass : d*(Fintype.card G : ℝ) ≤ A.card) :
    ∃ a : G, d*(Fintype.card J : ℝ) ≤
      ((univ.filter (fun j : J => a+offset j ∈ A)).card : ℝ) := by
  classical
  let score (x : G) : ℝ := if x ∈ A then 1 else 0
  obtain ⟨a, best⟩ := some_grid_retains_total_score (univ : Finset J)
    (fun j => Equiv.addRight (offset j)) score
  have total : (∑ x : G, score x) = (A.card : ℝ) := by
    simp [score, ← Finset.sum_filter]
  have local : (∑ j : J, score ((Equiv.addRight (offset j)) a)) =
      ((univ.filter (fun j : J => a+offset j ∈ A)).card : ℝ) := by
    simp [score, ← Finset.sum_filter]
  rw [card_univ, total, local] at best
  have pos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
  refine ⟨a, (le_of_mul_le_mul_left ?_ pos)⟩
  calc
    (Fintype.card G : ℝ)*(d*(Fintype.card J : ℝ)) =
        (Fintype.card J : ℝ)*(d*(Fintype.card G : ℝ)) := by ring
    _ ≤ (Fintype.card J : ℝ)*(A.card : ℝ) := mul_le_mul_of_nonneg_left mass (by positivity)
    _ ≤ _ := best

end E138Regularity.Higher
