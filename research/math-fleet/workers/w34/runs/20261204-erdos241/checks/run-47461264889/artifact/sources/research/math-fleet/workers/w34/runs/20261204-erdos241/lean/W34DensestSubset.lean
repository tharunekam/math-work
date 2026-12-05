import Mathlib

/-!
# A densest induced subset and its deletion degrees

The normalization uses the cube of cardinality. Removing any one vertex from
a maximizing set gives an explicit lower bound for the corresponding loss.
-/

namespace W34DensestSubset

variable {ι : Type*}

noncomputable def density (w : Finset ι → ℕ) (S : Finset ι) : ℝ :=
  (w S : ℝ) / (S.card : ℝ) ^ 3

theorem exists_densest (A : Finset ι) (w : Finset ι → ℕ) (hA : A.Nonempty) :
    ∃ B ⊆ A, B.Nonempty ∧
      ∀ C ⊆ A, C.Nonempty → density w C ≤ density w B := by
  classical
  let S := A.powerset.filter (fun C => C.Nonempty)
  have ha : A ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h), hA⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image S (density w) ⟨A, ha⟩
  rcases Finset.mem_filter.mp hB with ⟨hBA, hBne⟩
  refine ⟨B, Finset.mem_powerset.mp hBA, hBne, ?_⟩
  intro C hCA hC
  exact hmax C (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCA, hC⟩)

theorem density_mul_card_cube {w : Finset ι → ℕ} {B : Finset ι} (hB : B.Nonempty) :
    density w B * (B.card : ℝ) ^ 3 = (w B : ℝ) := by
  have hk : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hB
  unfold density
  exact div_mul_cancel₀ _ (ne_of_gt (pow_pos hk 3))

theorem densest_erase_degree [DecidableEq ι] {A B : Finset ι} {w : Finset ι → ℕ}
    (hBA : B ⊆ A)
    (hmax : ∀ C ⊆ A, C.Nonempty → density w C ≤ density w B)
    {i : ι} (hi : i ∈ B) (hk : 2 ≤ B.card) (hmono : w (B.erase i) ≤ w B) :
    density w B * ((B.card : ℝ) ^ 3 - ((B.card : ℝ) - 1) ^ 3) ≤
      ((w B - w (B.erase i) : ℕ) : ℝ) := by
  have hcard := Finset.card_erase_add_one hi
  have heNat : 0 < (B.erase i).card := by omega
  have he : (0 : ℝ) < (B.erase i).card := by exact_mod_cast heNat
  have hc : ((B.erase i).card : ℝ) + 1 = (B.card : ℝ) := by exact_mod_cast hcard
  have hm := hmax (B.erase i) ((Finset.erase_subset _ _).trans hBA)
    (Finset.card_pos.mp heNat)
  have hmul : (w (B.erase i) : ℝ) ≤ density w B * ((B.erase i).card : ℝ) ^ 3 :=
    (div_le_iff₀ (pow_pos he 3)).mp hm
  rw [show ((B.erase i).card : ℝ) = (B.card : ℝ) - 1 by linarith] at hmul
  have hB := density_mul_card_cube (w := w) (show B.Nonempty from ⟨i, hi⟩)
  rw [Nat.cast_sub hmono]
  linarith only [hmul, hB, show density w B * ((B.card : ℝ) ^ 3 -
    ((B.card : ℝ) - 1) ^ 3) = density w B * (B.card : ℝ) ^ 3 -
    density w B * ((B.card : ℝ) - 1) ^ 3 by ring]

end W34DensestSubset
