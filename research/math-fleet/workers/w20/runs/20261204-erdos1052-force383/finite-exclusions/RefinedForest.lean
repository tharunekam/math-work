import Mathlib

open scoped BigOperators

namespace FleetRefinedForest

/-- Removing a distinguished terminal costs at most C, including when the
    distinguished vertex was not terminal. -/
theorem weighted_erase_cap (E : Finset ℕ) (z : ℕ) (f : ℕ → ℚ) (C : ℚ)
    (nonneg : ∀ r ∈ E, 0 ≤ f r) (one : 1 ≤ C) (cap : f z ≤ C) :
    (∏ r ∈ E, f r) ≤ C * (∏ r ∈ E.erase z, f r) := by
  classical
  by_cases hz : z ∈ E
  · rw [← Finset.mul_prod_erase E f hz]
    exact mul_le_mul_of_nonneg_right cap
      (Finset.prod_nonneg (fun r hr => nonneg r (Finset.mem_of_mem_erase hr)))
  · have erase : E.erase z = E := by
      ext r
      constructor
      · exact Finset.mem_of_mem_erase
      · intro hr
        exact Finset.mem_erase.mpr ⟨fun eq => hz (eq ▸ hr), hr⟩
    rw [erase]
    calc
      (∏ r ∈ E, f r) = 1 * (∏ r ∈ E, f r) := by ring
      _ ≤ C * (∏ r ∈ E, f r) :=
        mul_le_mul_of_nonneg_right one (Finset.prod_nonneg nonneg)

/-- The refined charge never exceeds the original terminal charge. In particular
    this bounds the reserved large seed's charge by (z+1)/(z-1). -/
theorem refined_charge_le (r g : ℕ) (hr : 1 < r) (growth : 2 * r ≤ g + 1) :
    (((r : ℚ) + 1) / r) * (((g : ℚ) + 1) / ((g : ℚ) - 1)) ≤
      ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
  have rr : (1 : ℚ) < r := by exact_mod_cast hr
  have gr : 2 * (r : ℚ) ≤ (g : ℚ) + 1 := by exact_mod_cast growth
  have gg : (1 : ℚ) < g := by linarith
  have wbound : ((g : ℚ) + 1) / ((g : ℚ) - 1) ≤ (r : ℚ) / ((r : ℚ) - 1) := by
    apply (div_le_div_iff₀ (by linarith : 0 < (g : ℚ) - 1)
      (by linarith : 0 < (r : ℚ) - 1)).mpr
    nlinarith
  calc
    (((r : ℚ) + 1) / r) * (((g : ℚ) + 1) / ((g : ℚ) - 1)) ≤
        (((r : ℚ) + 1) / r) * ((r : ℚ) / ((r : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_left wbound (by positivity)
    _ = ((r : ℚ) + 1) / ((r : ℚ) - 1) := by
      have nz : (r : ℚ) ≠ 0 := by linarith
      have nz1 : (r : ℚ) - 1 ≠ 0 := by linarith
      field_simp

/- The product transport below adapts the proof of the canonical ancestor's
   `leaf_product` to variable potentials. It requires only Mathlib and does not
   import or assume any open ancestor proposition. -/

theorem weighted_leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (u w : ℕ → ℚ) (positive : ∀ r ∈ T, 0 < u r)
    (available : ∀ r ∈ T, 1 ≤ w r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i + 1)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T,
      r ∣ i + 1 → r ∣ j + 1 → i = j)
    (step : ∀ r ∈ T, ∀ i ∈ T, r ∣ i + 1 → u i * w i ≤ w r) :
    (∏ r ∈ T, u r) ≤ ∏ r ∈ E, (u r * w r) := by
  classical
  let I := T \ E
  let v := fun r => u r * w r
  choose! f hf using child
  have inj : Set.InjOn f (I : Set ℕ) := by
    intro i hi j hj same
    exact unique _ (hf i hi).1 _ (Finset.mem_sdiff.mp hi).1
      _ (Finset.mem_sdiff.mp hj).1 (hf i hi).2 (same ▸ (hf j hj).2)
  have inc : I.image f ⊆ T := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact (hf i hi).1
  have vpos {r : ℕ} (hr : r ∈ T) : 0 < v r :=
    mul_pos (positive r hr) (zero_lt_one.trans_le (available r hr))
  have bound (i : ℕ) (hi : i ∈ I) : v i ≤ w (f i) :=
    step _ (hf i hi).1 _ (Finset.mem_sdiff.mp hi).1 (hf i hi).2
  have paid : (∏ i ∈ I, v i) ≤ ∏ r ∈ T, w r := by
    calc
      (∏ i ∈ I, v i) ≤ ∏ i ∈ I, w (f i) :=
        Finset.prod_le_prod
          (fun i hi => (vpos (Finset.mem_sdiff.mp hi).1).le) bound
      _ = ∏ r ∈ I.image f, w r := (Finset.prod_image inj).symm
      _ ≤ ∏ r ∈ T, w r :=
        Finset.prod_le_prod_of_subset_of_one_le inc
          (fun r hr => zero_le_one.trans (available r (inc hr)))
          (fun r hr _ => available r hr)
  have identity : (∏ r ∈ T, w r) * (∏ r ∈ T, u r) = ∏ r ∈ T, v r := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun r _ => by dsimp [v]; ring)
  have unonneg : 0 ≤ ∏ r ∈ T, u r :=
    Finset.prod_nonneg (fun r hr => (positive r hr).le)
  have total := mul_le_mul_of_nonneg_right paid unonneg
  rw [identity] at total
  have split : (∏ r ∈ I, v r) * (∏ r ∈ E, v r) = ∏ r ∈ T, v r :=
    Finset.prod_sdiff sub
  rw [← split] at total
  have ipos : 0 < ∏ r ∈ I, v r :=
    Finset.prod_pos (fun r hr => vpos (Finset.mem_sdiff.mp hr).1)
  exact le_of_mul_le_mul_left total ipos

/-- A certified lower bound g(r) for the first possible prime parent gives the
    refined terminal charge ((r+1)/r) * ((g(r)+1)/(g(r)-1)). -/
theorem refined_leaf_product (T E : Finset ℕ) (sub : E ⊆ T)
    (large : ∀ r ∈ T, 1 < r)
    (child : ∀ i ∈ T \ E, ∃ r ∈ T, r ∣ i + 1)
    (unique : ∀ r ∈ T, ∀ i ∈ T, ∀ j ∈ T,
      r ∣ i + 1 → r ∣ j + 1 → i = j)
    (g : ℕ → ℕ)
    (growth : ∀ r ∈ T, 2 * r ≤ g r + 1)
    (first : ∀ r ∈ T, ∀ i ∈ T, r ∣ i + 1 → g r ≤ i) :
    (∏ r ∈ T, (((r : ℚ) + 1) / r)) ≤
      ∏ r ∈ E, ((((r : ℚ) + 1) / r) *
        (((g r : ℚ) + 1) / ((g r : ℚ) - 1))) := by
  let u := fun r : ℕ => ((r : ℚ) + 1) / r
  let w := fun r : ℕ => ((g r : ℚ) + 1) / ((g r : ℚ) - 1)
  have pos {r : ℕ} (hr : r ∈ T) : (1 : ℚ) < r := by exact_mod_cast large r hr
  have lower {r : ℕ} (hr : r ∈ T) : 2 * (r : ℚ) ≤ (g r : ℚ) + 1 := by
    exact_mod_cast growth r hr
  have gpos {r : ℕ} (hr : r ∈ T) : (1 : ℚ) < g r := by
    have := pos hr
    have := lower hr
    linarith
  have upos (r : ℕ) (hr : r ∈ T) : 0 < u r := by
    have := pos hr
    dsimp [u]
    apply div_pos <;> linarith
  have wone (r : ℕ) (hr : r ∈ T) : 1 ≤ w r := by
    have := gpos hr
    dsimp [w]
    exact (le_div_iff₀ (by linarith : 0 < (g r : ℚ) - 1)).mpr (by linarith)
  have wbound {r : ℕ} (hr : r ∈ T) : w r ≤ (r : ℚ) / ((r : ℚ) - 1) := by
    have rr := pos hr
    have gg := gpos hr
    have gr := lower hr
    dsimp [w]
    apply (div_le_div_iff₀ (by linarith : 0 < (g r : ℚ) - 1)
      (by linarith : 0 < (r : ℚ) - 1)).mpr
    nlinarith
  have step (r : ℕ) (hr : r ∈ T) (i : ℕ) (hi : i ∈ T)
      (edge : r ∣ i + 1) : u i * w i ≤ w r := by
    have ii := pos hi
    have gg := gpos hr
    have gi : (g r : ℚ) ≤ i := by exact_mod_cast first r hr i hi edge
    calc
      u i * w i ≤ u i * ((i : ℚ) / ((i : ℚ) - 1)) :=
        mul_le_mul_of_nonneg_left (wbound hi) (upos i hi).le
      _ = ((i : ℚ) + 1) / ((i : ℚ) - 1) := by
        have nz : (i : ℚ) ≠ 0 := by linarith
        have nz1 : (i : ℚ) - 1 ≠ 0 := by linarith
        dsimp [u]
        field_simp
      _ ≤ w r := by
        dsimp [w]
        apply (div_le_div_iff₀ (by linarith : 0 < (i : ℚ) - 1)
          (by linarith : 0 < (g r : ℚ) - 1)).mpr
        nlinarith
  exact weighted_leaf_product T E sub u w upos wone child unique step

end FleetRefinedForest
