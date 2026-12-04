import CanonicalScaffold

/-!
# Filling one bipartite crown class before the other

This supporting construction applies to arbitrary finite independent cores and
bipartite crowns. It retains the core, fills the first crown class as far as
possible, and scales the second class to obtain total mass one half.
-/

namespace W22Vega13

open scoped BigOperators

theorem bounded_mass_ratio (r z : ℝ) (hr : 0 ≤ r) (hrz : r ≤ z) :
    0 ≤ r / z ∧ r / z ≤ 1 ∧ (r / z) * z = r := by
  by_cases hz : z = 0
  · have hr' : r = 0 := le_antisymm (by simpa only [hz] using hrz) hr
    simp only [hz, hr', div_zero, zero_le_one, le_refl, zero_mul, and_self]
  · have hz' : 0 < z := lt_of_le_of_ne (le_trans hr hrz) (Ne.symm hz)
    exact ⟨div_nonneg hr (le_of_lt hz'), (div_le_one hz').mpr hrz, div_mul_cancel₀ r hz⟩

theorem scaled_product_zero (a b x y : ℝ) (hxy : x * y = 0) :
    (a * x) * (b * y) = 0 := by
  rcases mul_eq_zero.mp hxy with hx | hy
  · simp only [hx, mul_zero, zero_mul]
  · simp only [hy, mul_zero]

/-- Choose the two crown masses independently. The exact support constraints
imply a directed energy bound of twice their product. -/
theorem bipartite_crown_functions_with_masses
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (w f g h : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hdom : ∀ x, f x + g x + h x ≤ w x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (x y : ℝ) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ ∑ z, g z) (hy : y ≤ ∑ z, h z)
    (hmass : (∑ z, f z) + x + y = 1 / 2) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ z, ∑ z', if R z z' then s z * s z' else 0) ≤ 2 * x * y := by
  let a : ℝ := x / ∑ z, g z
  let b : ℝ := y / ∑ z, h z
  obtain ⟨ha0, ha1, hag⟩ := bounded_mass_ratio x (∑ z, g z) hx0 hx
  obtain ⟨hb0, hb1, hbh⟩ := bounded_mass_ratio y (∑ z, h z) hy0 hy
  change 0 ≤ a at ha0
  change a ≤ 1 at ha1
  change a * (∑ z, g z) = x at hag
  change 0 ≤ b at hb0
  change b ≤ 1 at hb1
  change b * (∑ z, h z) = y at hbh
  have hsumg : (∑ z, a * g z) = x := by rw [← Finset.mul_sum]; exact hag
  have hsumh : (∑ z, b * h z) = y := by rw [← Finset.mul_sum]; exact hbh
  let s : V → ℝ := fun z => f z + a * g z + b * h z
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z
    have hag' : a * g z ≤ g z := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hg z)
    have hbh' : b * h z ≤ h z := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb1 (hh z)
    refine ⟨add_nonneg (add_nonneg (hf z) (mul_nonneg ha0 (hg z)))
      (mul_nonneg hb0 (hh z)), ?_⟩
    exact le_trans (add_le_add (add_le_add (le_refl (f z)) hag') hbh') (hdom z)
  · simpa only [s, Finset.sum_add_distrib, hsumg, hsumh] using hmass
  · have hzero (z z' : V) (hzz' : R z z') :
        f z * f z' = 0 ∧ f z * (a * g z') = 0 ∧ f z * (b * h z') = 0 ∧
        (a * g z) * f z' = 0 ∧ (b * h z) * f z' = 0 ∧
        (a * g z) * (a * g z') = 0 ∧ (b * h z) * (b * h z') = 0 := by
      obtain ⟨hff, hfg, hfh, hgf, hhf, hgg, hhh⟩ := hz z z' hzz'
      refine ⟨hff, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [one_mul] using scaled_product_zero 1 a (f z) (g z') hfg
      · simpa only [one_mul] using scaled_product_zero 1 b (f z) (h z') hfh
      · simpa only [one_mul] using scaled_product_zero a 1 (g z) (f z') hgf
      · simpa only [one_mul] using scaled_product_zero b 1 (h z) (f z') hhf
      · exact scaled_product_zero a a (g z) (g z') hgg
      · exact scaled_product_zero b b (h z) (h z') hhh
    have hq := crown_quadratic_bound R f (fun z => a * g z) (fun z => b * h z)
      (fun z => mul_nonneg ha0 (hg z)) (fun z => mul_nonneg hb0 (hh z)) hzero 1
    simpa only [one_mul, one_pow, mul_one, hsumg, hsumh] using hq

theorem greedy_crown_functions
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (w f g h : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hdom : ∀ x, f x + g x + h x ≤ w x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (hcore : (∑ x, f x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x, f x) + (∑ x, g x) + (∑ x, h x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        2 * min (∑ x, g x) (1 / 2 - ∑ x, f x) *
          (1 / 2 - (∑ x, f x) - min (∑ x, g x) (1 / 2 - ∑ x, f x)) := by
  let r : ℝ := 1 / 2 - ∑ x, f x
  let a : ℝ := ∑ x, g x
  let b : ℝ := ∑ x, h x
  have hr0 : 0 ≤ r := sub_nonneg.mpr hcore
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun x _ => hg x
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hh x
  have hy : r - min a r ≤ b := by
    by_cases h : r ≤ a
    · rw [min_eq_right h, sub_self]
      exact hb0
    · rw [min_eq_left (le_of_not_ge h)]
      dsimp only [r, a, b]
      linarith
  exact bipartite_crown_functions_with_masses R w f g h hf hg hh hdom hz
    (min a r) (r - min a r) (le_min ha0 hr0)
    (sub_nonneg.mpr (min_le_right a r)) (min_le_left a r) hy (by dsimp only [r]; ring)

theorem crown_partition_data
    {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y) :
    (∀ x, restrictWeights I w x + restrictWeights A w x + restrictWeights B w x ≤ w x) ∧
    (∀ x y, R x y →
      restrictWeights I w x * restrictWeights I w y = 0 ∧
      restrictWeights I w x * restrictWeights A w y = 0 ∧
      restrictWeights I w x * restrictWeights B w y = 0 ∧
      restrictWeights A w x * restrictWeights I w y = 0 ∧
      restrictWeights B w x * restrictWeights I w y = 0 ∧
      restrictWeights A w x * restrictWeights A w y = 0 ∧
      restrictWeights B w x * restrictWeights B w y = 0) := by
  have hII' : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
  have hIA' : ∀ x ∈ I, ∀ y ∈ A, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inr hy))
  have hIB' : ∀ x ∈ I, ∀ y ∈ B, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inr hy)
  have hAI' : ∀ x ∈ A, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIA' y hy x hx ((hsymm x y).mp hxy)
  have hBI' : ∀ x ∈ B, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIB' y hy x hx ((hsymm x y).mp hxy)
  constructor
  · intro x
    by_cases hi : x ∈ I
    · have ha : x ∉ A := fun ha => Finset.disjoint_left.mp hIA hi ha
      have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hIB hi hb
      simp only [restrictWeights, if_pos hi, if_neg ha, if_neg hb, add_zero, le_refl]
    · by_cases ha : x ∈ A
      · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
        simp only [restrictWeights, if_neg hi, if_pos ha, if_neg hb, zero_add, add_zero, le_refl]
      · by_cases hb : x ∈ B
        · simp only [restrictWeights, if_neg hi, if_neg ha, if_pos hb, zero_add, le_refl]
        · simpa only [restrictWeights, if_neg hi, if_neg ha, if_neg hb, zero_add] using hw x
  · intro x y hxy
    exact ⟨restrictWeights_mul_zero R I I hII' w x y hxy,
      restrictWeights_mul_zero R I A hIA' w x y hxy,
      restrictWeights_mul_zero R I B hIB' w x y hxy,
      restrictWeights_mul_zero R A I hAI' w x y hxy,
      restrictWeights_mul_zero R B I hBI' w x y hxy,
      restrictWeights_mul_zero R A A hA w x y hxy,
      restrictWeights_mul_zero R B B hB w x y hxy⟩

theorem greedy_crown
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        2 * min (∑ x ∈ A, w x) (1 / 2 - ∑ x ∈ I, w x) *
          (1 / 2 - (∑ x ∈ I, w x) - min (∑ x ∈ A, w x) (1 / 2 - ∑ x ∈ I, w x)) := by
  obtain ⟨hdom, hzero⟩ := crown_partition_data R hsymm w hw I A B hIA hIB hAB hI hA hB
  have hs := greedy_crown_functions R w (restrictWeights I w) (restrictWeights A w)
    (restrictWeights B w) (restrictWeights_nonneg I w hw) (restrictWeights_nonneg A w hw)
    (restrictWeights_nonneg B w hw) hdom hzero
    (by simpa only [restrictWeights_sum] using hcore)
    (by simpa only [restrictWeights_sum] using hcover)
  simpa only [restrictWeights_sum] using hs

theorem greedy_crown_cost_cap (u a : ℝ) (hu : 1 / 5 ≤ u) (ha : 1 / 5 ≤ a) :
    25 * (2 * min a (1 / 2 - u) * (1 / 2 - u - min a (1 / 2 - u))) ≤ 1 := by
  by_cases h : 1 / 2 - u ≤ a
  · rw [min_eq_right h]
    norm_num
  · rw [min_eq_left (le_of_not_ge h)]
    have h1 : 0 ≤ a - 1 / 5 := by linarith
    have h2 : 0 ≤ a + 1 / 5 - (1 / 2 - u) := by linarith
    nlinarith [mul_nonneg h1 h2]

theorem greedy_crown_sparse_half
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x))
    (hlargeI : 1 / 5 ≤ ∑ x ∈ I, w x) (hlargeA : 1 / 5 ≤ ∑ x ∈ A, w x) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsum, hquad⟩ :=
    greedy_crown R hsymm w hw I A B hIA hIB hAB hI hA hB hcore hcover
  have hcap := greedy_crown_cost_cap (∑ x ∈ I, w x) (∑ x ∈ A, w x) hlargeI hlargeA
  refine ⟨s, hs0, hsum, ?_⟩
  linarith

#print axioms bipartite_crown_functions_with_masses
#print axioms greedy_crown_functions
#print axioms crown_partition_data
#print axioms greedy_crown
#print axioms greedy_crown_cost_cap
#print axioms greedy_crown_sparse_half

end W22Vega13
