import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Finset

namespace Phantom167772161

private def h (p : ℕ) : ℚ := (p+1:ℚ)/(p-1:ℚ)
private def g (p : ℕ) : ℚ := (p:ℚ)/(p-1:ℚ)

private theorem h_pos {x : ℕ} (hx : 1 < x) : 0 < h x := by
  have hx' : (1 : ℚ) < x := by exact_mod_cast hx
  exact div_pos (by linarith) (by linarith)

private theorem g_one {x : ℕ} (hx : 1 < x) : 1 ≤ g x := by
  have hx' : (1 : ℚ) < x := by exact_mod_cast hx
  apply (le_div_iff₀ (by linarith : 0 < (x:ℚ)-1)).2
  linarith

/-- Every internal vertex charges one distinct child. The prime growth
condition gives a rational upper bound for all the remaining vertices. -/
theorem forest_ratio_bound (vertices internal : Finset ℕ)
    (sub : internal ⊆ vertices) (child : ℕ → ℕ)
    (mem : ∀ x ∈ internal, child x ∈ vertices)
    (unique : Set.InjOn child (↑internal : Set ℕ))
    (large : ∀ x ∈ vertices, 1 < x)
    (grow : ∀ x ∈ internal, 2 * child x ≤ x+1) :
    ∏ x ∈ vertices, (1+1/(x:ℚ)) ≤
      ∏ x ∈ vertices \ internal, ((x+1:ℚ)/(x-1:ℚ)) := by
  classical
  change _ ≤ ∏ x ∈ vertices \ internal, h x
  have split : ∀ x ∈ vertices, (1+1/(x:ℚ)) = h x / g x := by
    intro x hx
    have hx' : (1 : ℚ) < x := by exact_mod_cast large x hx
    have ha : (x:ℚ) ≠ 0 := by linarith
    have hb : (x:ℚ)-1 ≠ 0 := by linarith
    dsimp [h, g]
    field_simp
  have step (x : ℕ) (hx : x ∈ internal) : h x ≤ g (child x) := by
    have hx' : (1:ℚ) < x := by exact_mod_cast large x (sub hx)
    have hy' : (1:ℚ) < child x := by exact_mod_cast large _ (mem _ hx)
    have rel : (2:ℚ)*child x ≤ (x:ℚ)+1 := by exact_mod_cast grow _ hx
    apply (div_le_div_iff₀ (by linarith : 0 < (x:ℚ)-1)
      (by linarith : 0 < (child x:ℚ)-1)).2
    nlinarith
  have img : internal.image child ⊆ vertices := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem _ hx
  have charge : ∏ x ∈ internal, h x ≤ ∏ x ∈ vertices, g x := by
    calc
      _ ≤ ∏ x ∈ internal, g (child x) :=
        prod_le_prod (fun x hx => (h_pos (large x (sub hx))).le) step
      _ = ∏ y ∈ internal.image child, g y := (prod_image unique).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le img
        (fun x hx => le_trans (by decide) (g_one (large x (img hx))))
        (fun x hx _ => g_one (large x hx))
  rw [prod_congr rfl split, prod_div_distrib,
    div_le_iff₀ (prod_pos fun x hx => lt_of_lt_of_le (by decide) (g_one (large x hx)))]
  calc
    _ = (∏ x ∈ vertices \ internal, h x) * ∏ x ∈ internal, h x :=
      (prod_sdiff sub).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left charge
      (prod_nonneg fun x hx => (h_pos (large x (mem_sdiff.mp hx).1)).le)

end Phantom167772161

#print axioms Phantom167772161.forest_ratio_bound
