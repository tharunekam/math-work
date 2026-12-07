import Mathlib

/-!
Finite products for the two-colour local counting argument in Erdős 138.
The one-product telescope follows @tkaiman's canonical R1 reduction. The odd
cancellation follows @Katsurado's counting argument in upstream PR 110061.
-/

namespace Erdos138TwoColour

open Finset

private lemma product_difference {k : ℕ} (u v : Fin k → ℝ) :
    (∏ j : Fin k, u j) - (∏ j : Fin k, v j) =
      ∑ m : Fin k, ∏ j : Fin k, if j < m then u j else if j = m then u j - v j else v j := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin n, u i.castSucc) * u (Fin.last n) -
        (∏ i : Fin n, v i.castSucc) * v (Fin.last n) =
        ((∏ i : Fin n, u i.castSucc) - (∏ i : Fin n, v i.castSucc)) * v (Fin.last n) +
        (∏ i : Fin n, u i.castSucc) * (u (Fin.last n) - v (Fin.last n)) := by ring
    rw [hsplit, ih (fun i => u i.castSucc) (fun i => v i.castSucc), Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fin.prod_univ_castSucc]
      have hlast : ¬ (Fin.last n < m.castSucc) ∧ Fin.last n ≠ m.castSucc :=
        ⟨not_lt_of_ge (Fin.le_last _), (Fin.castSucc_lt_last m).ne'⟩
      simp only [hlast.1, hlast.2, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    · rw [Fin.prod_univ_castSucc]
      simp only [lt_irrefl, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have hlt : j.castSucc < Fin.last n := Fin.castSucc_lt_last j
      simp [hlt]

/-- Separate the coordinate at which a product changes from its other factors. -/
theorem product_difference_pivot {k : ℕ} (u v : Fin k → ℝ) :
    (∏ j, u j) - (∏ j, v j) =
      ∑ i, (u i - v i) * ∏ j ∈ univ.erase i, if j < i then u j else v j := by
  rw [product_difference]
  refine Finset.sum_congr rfl fun i _ => ?_
  let g (j : Fin k) := if j < i then u j else if j = i then u j - v j else v j
  change (∏ j, g j) = _
  rw [← Finset.mul_prod_erase univ g (mem_univ i)]
  have hi : g i = u i - v i := by simp [g]
  rw [hi]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  simp [g, (mem_erase.mp hj).1]

/-- The sum of the red and blue products with baseline density `δ`. -/
def colourCount {k : ℕ} (δ : ℝ) (F : Fin k → ℝ) : ℝ :=
  (∏ j, (δ + F j)) + (∏ j, ((1 - δ) - F j))

/-- Two sums of `k` terms, valid without any parity condition. -/
theorem ordinary_telescope {k : ℕ} (δ : ℝ) (F : Fin k → ℝ) :
    colourCount δ F - (δ ^ k + (1 - δ) ^ k) =
      (∑ i, F i * ∏ j ∈ univ.erase i, if j < i then δ + F j else δ) +
      ∑ i, (-F i) * ∏ j ∈ univ.erase i, if j < i then (1 - δ) - F j else 1 - δ := by
  have hr := product_difference_pivot (fun i => δ + F i) (fun _ => δ)
  have hb := product_difference_pivot (fun i => (1 - δ) - F i) (fun _ => 1 - δ)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, add_sub_cancel_left,
    sub_sub_cancel_left] at hr hb
  unfold colourCount
  linarith only [hr, hb]

/-- At the omitted coordinate the sum of the two uncentered colours is one. -/
def hole {k : ℕ} (δ : ℝ) (F : Fin k → ℝ) (m j : Fin k) : ℝ :=
  if j < m then (1 - δ) - F j else if j = m then 1 else -(δ + F j)

private theorem odd_first_telescope {k : ℕ} (hk : Odd k) (δ : ℝ) (F : Fin k → ℝ) :
    colourCount δ F = ∑ m, ∏ j, hole δ F m j := by
  have hneg : (∏ j, -(δ + F j)) = -(∏ j, (δ + F j)) := by
    calc
      (∏ j, -(δ + F j)) = (∏ j, ((-1 : ℝ) * (δ + F j))) := by simp
      _ = -(∏ j, (δ + F j)) := by rw [prod_mul_distrib]; simp [hk.neg_one_pow]
  calc
    colourCount δ F = (∏ j, ((1 - δ) - F j)) - (∏ j, -(δ + F j)) := by
      rw [hneg]; unfold colourCount; ring
    _ = _ := by
      rw [product_difference]
      refine sum_congr rfl fun m _ => prod_congr rfl fun j _ => ?_
      unfold hole
      split_ifs <;> ring

/-- The residual factor at a third coordinate in the second telescope. -/
def oddFactor {k : ℕ} (δ : ℝ) (F : Fin k → ℝ) (m i j : Fin k) : ℝ :=
  if j < i then hole δ F m j else hole δ (fun _ => 0) m j

private theorem hole_difference {k : ℕ} (δ : ℝ) (F : Fin k → ℝ) (m : Fin k) :
    (∏ j, hole δ F m j) - (∏ j, hole δ (fun _ => 0) m j) =
      ∑ i ∈ univ.erase m, (-F i) * ∏ j ∈ (univ.erase i).erase m, oddFactor δ F m i j := by
  rw [product_difference_pivot]
  let t (i : Fin k) := (hole δ F m i - hole δ (fun _ => 0) m i) *
    ∏ j ∈ univ.erase i, oddFactor δ F m i j
  change (∑ i, t i) = _
  have htm : t m = 0 := by simp [t, hole]
  rw [← Finset.sum_erase univ htm]
  refine sum_congr rfl fun i hi => ?_
  have him : i ≠ m := (mem_erase.mp hi).1
  have hiF : hole δ F m i - hole δ (fun _ => 0) m i = -F i := by
    unfold hole
    split_ifs <;> first | contradiction | ring
  have hm : oddFactor δ F m i m = 1 := by simp [oddFactor, hole]
  change (hole δ F m i - hole δ (fun _ => 0) m i) * _ = _
  rw [hiF, Finset.prod_erase (univ.erase i) hm]

/-- For odd length, one coordinate is absent and a distinct coordinate carries `-F`.
There are `k * (k-1)` ordered pairs, with `k-2` other factors in each term. -/
theorem odd_telescope {k : ℕ} (hk : Odd k) (δ : ℝ) (F : Fin k → ℝ) :
    colourCount δ F - (δ ^ k + (1 - δ) ^ k) =
      ∑ m, ∑ i ∈ univ.erase m, (-F i) *
        ∏ j ∈ (univ.erase i).erase m, oddFactor δ F m i j := by
  have hz : colourCount δ (fun _ : Fin k => 0) = δ ^ k + (1 - δ) ^ k := by
    simp [colourCount]
  rw [← hz, odd_first_telescope hk, odd_first_telescope hk, ← sum_sub_distrib]
  exact sum_congr rfl fun m _ => hole_difference δ F m

/-- Bounded red and blue densities yield bounded correlation factors. -/
theorem oddFactor_abs_le_one {k : ℕ} (δ : ℝ) (F : Fin k → ℝ)
    (hδ : 0 ≤ δ ∧ δ ≤ 1) (hF : ∀ j, 0 ≤ δ + F j ∧ δ + F j ≤ 1) (m i j : Fin k) :
    |oddFactor δ F m i j| ≤ 1 := by
  unfold oddFactor hole
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [(hF j).1, (hF j).2, hδ.1, hδ.2]

theorem odd_term_count (k : ℕ) :
    ∑ m : Fin k, (univ.erase m).card = k * (k - 1) := by
  simp [Finset.card_erase_of_mem]

theorem odd_remaining_count {k : ℕ} {m i : Fin k} (hi : i ≠ m) :
    ((univ.erase i).erase m).card = k - 2 := by
  have hm : m ∈ univ.erase i := mem_erase.mpr ⟨hi.symm, mem_univ m⟩
  rw [card_erase_of_mem hm, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  omega

end Erdos138TwoColour
