import FrequencyWindowBounds

namespace Fleet687.ClassicalPairs
open Set Finset

/-- An interior frequency has a stationary point with enough room for the
entire common Fresnel window. The proof uses the Lipschitz bound on the slope. -/
theorem interior_stationary (g dg : ℝ → ℝ) {a b L r y : ℝ} (ab : a ≤ b)
    (lp : 0 < L) (rp : 0 ≤ r)
    (df : ∀ x ∈ Set.Icc a b, HasDerivAt g (dg x) x)
    (bounded : ∀ x ∈ Set.Icc a b, |dg x| ≤ L)
    (lower : g b + L*r ≤ y) (upper : y ≤ g a - L*r) :
    ∃ x ∈ Set.Icc (a+r) (b-r), g x = y := by
  have gap := mul_nonneg lp.le rp
  have cont : ContinuousOn g (Set.Icc a b) := fun x hx ↦ (df x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,eq⟩ := intermediate_value_Icc' ab cont
    (show y ∈ Set.Icc (g b) (g a) by constructor <;> linarith)
  have lips {v w : ℝ} (vv : v ∈ Set.Icc a b) (ww : w ∈ Set.Icc a b) (vw : v ≤ w) :
      g v-g w ≤ L*(w-v) := by
    have raw := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (df z hz).hasDerivWithinAt)
      (fun z hz ↦ (show ‖dg z‖ ≤ L from bounded z hz)) (convex_Icc a b) vv ww
    have abs : |g w-g v| ≤ L*(w-v) := by simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr vw)] using raw
    linarith [neg_le_abs (g w-g v)]
  have l := lips (Set.left_mem_Icc.mpr ab) hx hx.1
  have u := lips hx (Set.right_mem_Icc.mpr ab) hx.2
  have l' : r ≤ x-a := le_of_mul_le_mul_left (by linarith : L*r ≤ L*(x-a)) lp
  have u' : r ≤ b-x := le_of_mul_le_mul_left (by linarith : L*r ≤ L*(b-x)) lp
  exact ⟨x,⟨by linarith,by linarith⟩,eq⟩

/-- Intersecting any integer mode set with a real frequency band costs its
length divided by the grid spacing, plus one endpoint. -/
theorem filtered_frequency_count (s : Finset ℕ) {u v L : ℝ} (lp : 0 < L)
    (uv : u ≤ v) (vp : 0 ≤ v) :
    (((s.filter fun k ↦ u ≤ L*k ∧ L*k ≤ v).card : ℕ) : ℝ) ≤ (v-u)/L+1 := by
  classical
  have subset : (s.filter fun k ↦ u ≤ L*k ∧ L*k ≤ v) ⊆ Finset.Icc ⌈u/L⌉₊ ⌊v/L⌋₊ := by
    intro k hk
    obtain ⟨_,lower,upper⟩ := mem_filter.mp hk
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr ((div_le_iff₀ lp).2 (by linarith)),
                        Nat.le_floor ((le_div_iff₀ lp).2 (by linarith))⟩
  have count := natural_frequency_count (div_nonneg vp lp.le) (div_le_div_of_nonneg_right uv lp.le)
  have sub : (((s.filter fun k ↦ u ≤ L*k ∧ L*k ≤ v).card:ℕ):ℝ) ≤
      ((Finset.Icc ⌈u/L⌉₊ ⌊v/L⌋₊).card:ℝ) := by exact_mod_cast card_le_card subset
  exact (sub.trans count).trans_eq (by ring)

#print axioms interior_stationary
#print axioms filtered_frequency_count
end Fleet687.ClassicalPairs
