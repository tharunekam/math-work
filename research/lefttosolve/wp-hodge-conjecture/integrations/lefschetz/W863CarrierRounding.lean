import W863RipsRealization
import W863BernsteinNatural

/-! Rounding small simplices in a clique carrier, without a retraction
or a hypothesis that the original simplex belongs to one fixed face. -/
namespace W863CarrierRounding

open W863RipsRealization
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Choose a single large coordinate at every point, coherently across
all appearances of the same point in a chain. -/
theorem exists_selector (ε : ℝ) (hε : (Fintype.card ι : ℝ) * ε < 1) :
    ∃ q : Point ι → ι, ∀ (t : Point ι), ε < t.val (q t) := by
  classical
  have h (t : Point ι) : ∃ i, ε < t.val i := by
    by_contra! hn
    have hle : (∑ i, t.val i) ≤ ∑ _i : ι, ε :=
      Finset.sum_le_sum fun i _ => hn i
    rw [t.property.2] at hle
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
    exact (not_lt_of_ge hle) hε
  choose q hq using h
  exact ⟨q, hq⟩

/-- Every positive coordinate of the affine vertex rounding is positive
at every point of a sufficiently small original simplex. -/
theorem rounded_support {j : ℕ} (ε : ℝ) (q : Point ι → ι)
    (hq : ∀ (t : Point ι), ε < t.val (q t))
    (s : Point (Fin (j+1)) → Point ι)
    (small : ∀ x y i, (s x).val i - (s y).val i < ε)
    (x : Point (Fin (j+1))) (i : ι)
    (hi : 0 < (_root_.stdSimplex.map
      (fun a => q (s (_root_.stdSimplex.vertex a))) x).val i) :
    0 < (s x).val i := by
  classical
  by_contra! hn
  have no_label (a : Fin (j+1)) :
      q (s (_root_.stdSimplex.vertex a)) ≠ i := by
    intro ha
    have large := hq (s (_root_.stdSimplex.vertex a))
    rw [ha] at large
    have close := small (_root_.stdSimplex.vertex a) x i
    linarith
  change 0 < FunOnFinite.linearMap ℝ ℝ
    (fun a => q (s (_root_.stdSimplex.vertex a))) x.val i at hi
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter] at hi
  simp [no_label] at hi

/-- A segment from a clique point to any point supported on its positive
coordinates stays in the same carrier, including at the two endpoints. -/
theorem support_segment {E : Type*} [PseudoMetricSpace E] (c : ι → E)
    (δ : ℝ) (t u : Point ι) (ht : t ∈ Carrier c δ)
    (hs : ∀ i, 0 < u.val i → 0 < t.val i)
    (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    ∃ p ∈ Carrier c δ, ∀ i, p.val i = (1-r)*t.val i + r*u.val i := by
  let p : Point ι := ⟨fun i => (1-r)*t.val i + r*u.val i,
    fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hr₁) (t.property.1 i))
      (mul_nonneg hr₀ (u.property.1 i)), by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        t.property.2, u.property.2]
      ring⟩
  have positive (i : ι) (hi : 0 < p.val i) : 0 < t.val i := by
    by_contra! hn
    have ht0 : t.val i = 0 := le_antisymm hn (t.property.1 i)
    have hu0 : u.val i = 0 := le_antisymm
      (le_of_not_gt fun hu => (not_lt_of_ge hn) (hs i hu)) (u.property.1 i)
    change 0 < (1-r)*t.val i + r*u.val i at hi
    simp [ht0, hu0] at hi
  exact ⟨p, fun i j hi hj => ht i j (positive i hi) (positive j hj), fun _ => rfl⟩

/-- The entire straight rounding prism stays inside the carrier, pointwise.
The choice of labels depends only on the original vertex images. -/
theorem rounded_segment {E : Type*} [PseudoMetricSpace E] (c : ι → E)
    (δ ε : ℝ) (q : Point ι → ι) (hq : ∀ (t : Point ι), ε < t.val (q t))
    {j : ℕ} (s : Point (Fin (j+1)) → Point ι)
    (inside : ∀ x, s x ∈ Carrier c δ)
    (small : ∀ x y i, (s x).val i - (s y).val i < ε)
    (x : Point (Fin (j+1))) (r : ℝ) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    ∃ p ∈ Carrier c δ, ∀ i, p.val i = (1-r)*(s x).val i +
      r*(_root_.stdSimplex.map (fun a => q (s (_root_.stdSimplex.vertex a))) x).val i := by
  exact support_segment c δ (s x)
    (_root_.stdSimplex.map (fun a => q (s (_root_.stdSimplex.vertex a))) x)
    (inside x) (fun i hi => rounded_support ε q hq s small x i hi) r hr₀ hr₁

end W863CarrierRounding
