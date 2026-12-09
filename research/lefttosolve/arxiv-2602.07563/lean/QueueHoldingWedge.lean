import QueueHoldingBounds

noncomputable section
namespace WastlundQueueHoldingWedge

open WastlundQueueHoldingProducts

/-- Denominator product expressed in the variable t = 1-u. -/
def denominator (t : ℂ) : List ℝ → ℂ
  | [] => 1
  | a :: xs => ((1-(a : ℂ))+(a : ℂ)*t)*denominator t xs

theorem product_inverse (u : ℂ) (xs : List ℝ) :
    product u xs = (denominator (1-u) xs)⁻¹ := by
  induction xs with
  | nil => simp [product, denominator]
  | cons a xs ih =>
    rw [product, denominator, ih, holding]
    have he : (1-(a : ℂ))+(a : ℂ)*(1-u) = 1-(a : ℂ)*u := by ring
    rw [he, mul_inv_rev, mul_comm]

/-- Products of affine factors inherit any common strictly positive real part
for the rotated monomials of all degrees that occur. -/
theorem positive_denominator (t c : ℂ) (xs : List ℝ)
    (hx : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ 1)
    (hc : ∀ j ≤ xs.length, 0 < (c*t^j).re) :
    0 < (c*denominator t xs).re := by
  induction xs generalizing c with
  | nil => simpa [denominator] using hc 0 (by simp)
  | cons a xs ih =>
    obtain ⟨ha,hb⟩ := hx a (by simp)
    have ht := fun b (h : b ∈ xs) => hx b (List.mem_cons_of_mem _ h)
    have h₁ := ih c ht (fun j hj => hc j (by simp; omega))
    have h₂ := ih (c*t) ht (by
      intro j hj
      have he : (c*t)*t^j = c*t^(j+1) := by rw [pow_succ]; ring
      rw [he]
      exact hc (j+1) (by simp; omega))
    have he : c*denominator t (a::xs) =
        (((1-a : ℝ) : ℂ))*(c*denominator t xs) +
        (a : ℂ)*((c*t)*denominator t xs) := by
      rw [denominator]
      push_cast
      ring
    rw [he, Complex.add_re]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    by_cases h : 0 < a
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hb) h₁.le) (mul_pos h h₂)
    · have hz : a = 0 := le_antisymm (le_of_not_gt h) ha
      simpa [hz] using h₁

theorem positive_product (u c : ℂ) (xs : List ℝ)
    (hx : ∀ a ∈ xs, 0 ≤ a ∧ a ≤ 1)
    (hc : ∀ j ≤ xs.length, 0 < (c*(1-u)^j).re) :
    0 < (c⁻¹ * product u xs).re := by
  have he := positive_denominator (1-u) c xs hx hc
  have hne : c*denominator (1-u) xs ≠ 0 := by
    intro h
    simpa [h] using he
  rw [product_inverse, mul_comm, ← mul_inv_rev, Complex.inv_re]
  exact div_pos he (Complex.normSq_pos.mpr hne)

private theorem positive_eval (u c : ℂ) (ps : List Atom)
    (h : ∀ p ∈ ps, 0 ≤ p.weight ∧ 0 < (c * product u p.scales).re) :
    0 ≤ (c*eval u ps).re ∧
      (0 < (ps.map Atom.weight).sum → 0 < (c*eval u ps).re) := by
  induction ps with
  | nil => simp [eval]
  | cons p ps ih =>
    obtain ⟨hw,hp⟩ := h p (by simp)
    obtain ⟨ht,ht'⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have he : c*eval u (p::ps) =
        (p.weight : ℂ)*(c*product u p.scales)+c*eval u ps := by rw [eval]; ring
    rw [he,Complex.add_re]
    simp only [Complex.mul_re (p.weight : ℂ), Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    refine ⟨add_nonneg (mul_nonneg hw hp.le) ht, ?_⟩
    intro hs
    by_cases hh : 0 < p.weight
    · exact add_pos_of_pos_of_nonneg (mul_pos hh hp) ht
    · have hz : p.weight = 0 := le_antisymm (le_of_not_gt hh) hw
      have hrest : 0 < (ps.map Atom.weight).sum := by simpa [hz] using hs
      simpa [hz] using ht' hrest

/-- Purely algebraic simultaneous separator for the actual finite positive mixtures. -/
theorem separated {u c : ℂ} {L : ℕ} (ps : List Atom)
    (ha : ∀ p ∈ ps, admissible p ∧ p.scales.length ≤ L)
    (hm : 0 < (ps.map Atom.weight).sum)
    (hc : ∀ j ≤ L, 0 < (c*(1-u)^j).re) : eval u ps ≠ 0 := by
  have hs := positive_eval u c⁻¹ ps (by
    intro p hp
    obtain ⟨hg,hl⟩ := ha p hp
    exact ⟨hg.1, positive_product u c p.scales hg.2 (fun j hj => hc j (hj.trans hl))⟩)
  intro e
  simpa [e] using hs.2 hm

end WastlundQueueHoldingWedge
