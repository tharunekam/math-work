import SharedBohrRowCharts

namespace E138Regularity.Higher
open Finset

/-- A local Freiman difference chart on an ordinary common-step interval
has a single affine formula on every original marked point. The row may
be sparse, and the constant is chosen from an actual marked point. -/
theorem original_row_affine_on_common_step {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (K : ℕ) (a q : G) (S : Finset (Fin K)) (f φ : G → H) (D : Set G)
    (zero : φ 0 = 0) (step : q ∈ D) (prefix : ∀ j < K, j • q ∈ D)
    (add : ∀ x ∈ D, ∀ y ∈ D, x+y ∈ D → φ (x+y) = φ x+φ y)
    (actual : ∀ i ∈ S, ∀ j ∈ S,
      φ ((a+i.val • q)-(a+j.val • q)) = f (a+i.val • q)-f (a+j.val • q)) :
    ∃ b : H, ∀ j ∈ S, f (a+j.val • q) = b+j.val • φ q := by
  classical
  have linear (t : ℕ) (ht : t < K) : φ (t • q) = t • φ q := by
    induction t with
    | zero => simpa only [zero_nsmul] using zero
    | succ t ih =>
      have tsub : t < K := by omega
      have inside : t • q + q ∈ D := by simpa only [succ_nsmul] using prefix (t+1) ht
      simpa only [succ_nsmul, ih tsub] using add (t • q) (prefix t tsub) q step inside
  by_cases hit : S.Nonempty
  · let i := S.min' hit
    have hi : i ∈ S := S.min'_mem hit
    refine ⟨f (a+i.val • q)-i.val • φ q, ?_⟩
    intro j hj
    have ij : i.val ≤ j.val := S.min'_le j hj
    have atQ : (j.val-i.val) • q+i.val • q = j.val • q := by
      rw [← add_nsmul, Nat.sub_add_cancel ij]
    have atF : (j.val-i.val) • φ q+i.val • φ q = j.val • φ q := by
      rw [← add_nsmul, Nat.sub_add_cancel ij]
    have de : (a+j.val • q)-(a+i.val • q) = (j.val-i.val) • q := by
      rw [← atQ]
      abel
    have eq := actual j hj i hi
    rw [de, linear (j.val-i.val) (lt_of_le_of_lt (Nat.sub_le _ _) j.isLt)] at eq
    calc
      f (a+j.val • q) = f (a+i.val • q)+(j.val-i.val) • φ q := by rw [eq]; abel
      _ = (f (a+i.val • q)-i.val • φ q)+j.val • φ q := by rw [← atF]; abel
  · exact ⟨0, fun j hj => (hit ⟨j, hj⟩).elim⟩

end E138Regularity.Higher
