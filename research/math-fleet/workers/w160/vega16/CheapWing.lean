import W160Mask

/-! A linear sufficient condition for a saturated independent set and an
independent donor set. The tangent parameter is any real number. -/

namespace W160CheapWing

open W160VegaRounding

noncomputable def onSet (I : Finset V) (w : V → ℝ) (x : V) : ℝ :=
  if x ∈ I then w x else 0

noncomputable def degreeTo (I : Finset V) (w : V → ℝ) (y : V) : ℝ :=
  ∑ x, if adj x y then onSet I w x else 0

private theorem onSet_nonneg (I : Finset V) (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (x : V) : 0 ≤ onSet I w x := by
  by_cases hx : x ∈ I <;> simp [onSet,hx,hw x]

private theorem no_internal (I : Finset V) (w : V → ℝ)
    (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) {x y : V} (h : adj x y) :
    onSet I w x * onSet I w y = 0 := by
  by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> simp [onSet,hx,hy]
  exact (hi x hx y hy h).elim

private theorem cross_reorder (I : Finset V) (w g : V → ℝ) :
    (∑ x, ∑ y, if adj x y then onSet I w x*g y else 0) =
      ∑ y, degreeTo I w y * g y := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [degreeTo, Finset.sum_mul, ite_mul, zero_mul]

set_option maxRecDepth 10000 in
private theorem symmetric_adj : ∀ x y : V, adj x y ↔ adj y x := by decide +kernel

/-- Donor vertices may have different price bounds. Their weighted sum controls
the energy, so a costly last pivot can be financed by less costly donors. -/
theorem sparse_mask_of_priced_wing (I B : Finset V) (w g price : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hdisj : Disjoint I B)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) (hbnd : ∀ x ∈ B, ∀ y ∈ B, ¬ adj x y)
    (hg : ∀ z, 0 ≤ g z ∧ g z ≤ w z) (hsupp : ∀ z, z ∉ B → g z = 0)
    (hm : (∑ x, onSet I w x) + (∑ x, g x) = 1/2)
    (hprice : ∀ y ∈ B, degreeTo I w y ≤ price y)
    (hbudget : 2*(∑ y, price y*g y) ≤ 1/25) :
    ∃ (K : Finset V) (j : V), j ∉ K ∧
      (∑ x ∈ K, w x) ≤ 1/2 ∧ 1/2 - (∑ x ∈ K, w x) ≤ w j ∧
      25 * energy (choose w K j) ≤ 1 := by
  have bound (x : V) : 0 ≤ onSet I w x + g x ∧ onSet I w x + g x ≤ w x := by
    refine ⟨add_nonneg (onSet_nonneg I w hw x) (hg x).1, ?_⟩
    by_cases hi : x ∈ I
    · have hb : x ∉ B := fun h => Finset.disjoint_left.mp hdisj hi h
      simp [onSet,hi,hsupp x hb]
    · simpa [onSet,hi] using (hg x).2
  have hpoint (x y : V) :
      (if adj x y then (onSet I w x+g x)*(onSet I w y+g y) else 0) =
      (if adj x y then onSet I w x*g y else 0) +
      (if adj y x then onSet I w y*g x else 0) := by
    by_cases h : adj x y
    · have h' := (symmetric_adj x y).1 h
      simp only [if_pos h, if_pos h']
      have ha := no_internal I w hind h
      have hg' : g x * g y = 0 := by
        by_cases hx : x ∈ B
        · have hy : y ∉ B := fun hy => hbnd x hx y hy h
          rw [hsupp y hy, mul_zero]
        · rw [hsupp x hx, zero_mul]
      nlinarith only [ha,hg']
    · have h' : ¬ adj y x := fun hp => h ((symmetric_adj x y).2 hp)
      simp [h,h']
  have he : energy (fun x => onSet I w x+g x) =
      2*∑ y, degreeTo I w y*g y := by
    unfold energy
    simp_rw [hpoint]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => if adj y x then onSet I w y*g x else 0)]
    rw [cross_reorder I w g]
    ring
  have hcost : (∑ y, degreeTo I w y*g y) ≤ ∑ y, price y*g y := by
    apply Finset.sum_le_sum
    intro y _
    by_cases hy : y ∈ B
    · exact mul_le_mul_of_nonneg_right (hprice y hy) (hg y).1
    · simp [hsupp y hy]
  apply mask_of_half w (fun x => onSet I w x+g x) bound
  · rwa [Finset.sum_add_distrib]
  · rw [he]
    linarith only [hcost, hbudget]

theorem sparse_mask_of_cheap_wing (I B : Finset V) (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hdisj : Disjoint I B)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y)
    (hbnd : ∀ x ∈ B, ∀ y ∈ B, ¬ adj x y)
    (hleft : (∑ x, onSet I w x) ≤ 1/2)
    (hcover : 1/2 ≤ (∑ x, onSet I w x) + ∑ x, onSet B w x)
    (z : ℝ)
    (hcheap : ∀ y ∈ B, degreeTo I w y ≤ 2*z - 50*z^2 * (1/2 - ∑ x, onSet I w x)) :
    ∃ (K : Finset V) (j : V), j ∉ K ∧
      (∑ x ∈ K, w x) ≤ 1/2 ∧ 1/2 - (∑ x ∈ K, w x) ≤ w j ∧
      25 * energy (choose w K j) ≤ 1 := by
  let r : ℝ := 1/2 - ∑ x, onSet I w x
  let n : ℝ := ∑ x, onSet B w x
  let k : ℝ := r/n
  let g : V → ℝ := fun x => k*onSet B w x
  let c : ℝ := 2*z-50*z^2*r
  have hr : 0 ≤ r := sub_nonneg.mpr hleft
  have hn : 0 ≤ n := Finset.sum_nonneg (fun x _ => onSet_nonneg B w hw x)
  have hcap : r ≤ n := by dsimp only [r,n]; linarith only [hcover]
  have hk0 : 0 ≤ k := div_nonneg hr hn
  have hk1 : k ≤ 1 := by
    by_cases h : n = 0
    · simp [k,h]
    · exact (div_le_one (lt_of_le_of_ne hn h.symm)).mpr hcap
  have hkn : k*n = r := by
    by_cases h : n = 0
    · have hr' := le_antisymm (hcap.trans h.le) hr
      simp [h,hr']
    · exact div_mul_cancel₀ _ h
  have hg (x : V) : 0 ≤ g x := mul_nonneg hk0 (onSet_nonneg B w hw x)
  have hg_sum : (∑ x, g x) = r := by
    change (∑ x, k * onSet B w x) = r
    rw [← Finset.mul_sum]
    exact hkn
  apply sparse_mask_of_priced_wing I B w g (fun _ => c) hw hdisj hind hbnd
  · intro x
    refine ⟨hg x, ?_⟩
    by_cases hx : x ∈ B
    · simpa [g,onSet,hx] using mul_le_of_le_one_left (hw x) hk1
    · simp [g,onSet,hx,hw x]
  · intro x hx
    simp [g,onSet,hx]
  · rw [hg_sum]
    dsimp only [r]
    ring
  · exact hcheap
  · rw [← Finset.mul_sum,hg_sum]
    dsimp only [c]
    nlinarith only [sq_nonneg (10*z*r-1/5)]

end W160CheapWing
