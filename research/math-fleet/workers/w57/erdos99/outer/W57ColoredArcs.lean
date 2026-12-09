import W57ArcBuckets

namespace W57.ColoredArcs

/-- On a circle of radius D, if there are more than D sites of m colors and
D ≥ 2m, two distinct sites with the same color lie at distance below 13m. -/
theorem exists_close_pair {m : ℕ} (hm : 0 < m) (P : Finset ℂ) {D : ℝ}
    (hD : 2 * (m : ℝ) ≤ D) (hc : D < (P.card : ℝ))
    (hnorm : ∀ z ∈ P, ‖z‖ = D) (color : ℂ → Fin m) :
    ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ color x = color y ∧ dist x y < 13 * (m : ℝ) := by
  classical
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hDpos : 0 < D := by linarith
  let d : ℝ := D / m
  have hd : 2 ≤ d := (le_div_iff₀ hm').mpr hD
  have hdpos : 0 < d := by linarith
  let t : ℕ := ⌈d/2⌉₊
  let coord (z : ℂ) : ℝ := (z.arg + Real.pi) * d / 13
  let bin (z : ℂ) : ℕ := ⌊coord z⌋₊
  let f (z : ℂ) : Fin m × ℕ := (color z, bin z)
  let T : Finset (Fin m × ℕ) := Finset.univ ×ˢ Finset.range t
  have hcoord (z : ℂ) : 0 ≤ coord z := by
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg (by linarith [Complex.neg_pi_lt_arg z]) hdpos.le
  have hmap (z : ℂ) (_ : z ∈ P) : f z ∈ T := by
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr ?_⟩
    apply (Nat.floor_lt (hcoord z)).mpr
    have hang : z.arg + Real.pi < (13 : ℝ)/2 := by linarith [Complex.arg_le_pi z, Real.pi_lt_d2]
    have hmul := mul_lt_mul_of_pos_right hang hdpos
    have hceil : d/2 ≤ (t : ℝ) := Nat.le_ceil _
    dsimp only [coord]
    nlinarith only [hmul,hceil]
  have ht : (t : ℝ) < d := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ d/2 by linarith)
    change (⌈d/2⌉₊ : ℝ) < d
    linarith
  have hmd : d * (m : ℝ) = D := div_mul_cancel₀ _ hm'.ne'
  have hT : T.card * 1 < P.card := by
    have hval : (T.card : ℝ) = (m : ℝ) * t := by simp [T]
    have hlt := mul_lt_mul_of_pos_right ht hm'
    have hreal : (T.card : ℝ) < (P.card : ℝ) := by rw [hval]; nlinarith only [hlt,hmd,hc]
    simpa using (show T.card < P.card by exact_mod_cast hreal)
  obtain ⟨i,_,hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hT
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hi
  obtain ⟨hxP,hxi⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyP,hyi⟩ := Finset.mem_filter.mp hy
  have he : f x = f y := hxi.trans hyi.symm
  have hbin : bin x = bin y := congrArg Prod.snd he
  have hlo (s : ℂ) : (bin s : ℝ) ≤ coord s := Nat.floor_le (hcoord s)
  have hhi (s : ℂ) : coord s < (bin s : ℝ) + 1 := Nat.lt_floor_add_one (coord s)
  have h₁ := hlo x
  have h₂ := hhi x
  rw [hbin] at h₁ h₂
  have h₃ := hlo y
  have h₄ := hhi y
  dsimp only [coord] at h₁ h₂ h₃ h₄
  have hspan : |d * (x.arg - y.arg)| < 13 := by
    apply abs_lt.mpr
    constructor <;> nlinarith only [h₁,h₂,h₃,h₄]
  rw [abs_mul,abs_of_nonneg hdpos.le] at hspan
  have hscaled := mul_lt_mul_of_pos_right hspan hm'
  refine ⟨x,hxP,y,hyP,hxy,congrArg Prod.fst he,?_⟩
  apply (W57.ArcBuckets.dist_le_radius_mul_arg_sub (hnorm x hxP) (hnorm y hyP)).trans_lt
  calc
    D * |x.arg - y.arg| = (d * |x.arg - y.arg|) * m := by rw [← hmd]; ring
    _ < _ := hscaled

end W57.ColoredArcs
#print axioms W57.ColoredArcs.exists_close_pair
