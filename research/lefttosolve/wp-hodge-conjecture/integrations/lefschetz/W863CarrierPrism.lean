import W863CarrierChains

/-! Point-valued affine prism pieces. Unlike the ambient vector-space cylinder,
these pieces stay in the barycentric simplex without requiring a global retraction.
The smallness hypothesis is used only for clique-carrier support. -/
namespace W863CarrierPrism

open OMA.S_wp_hodge_conjecture W863RipsRealization W863CarrierChains
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

noncomputable def point (t u : Point ι) (τ : Point (Fin 2)) : Point ι := by
  let r := τ.val 1
  have h0 : 0 ≤ r := τ.property.1 1
  have h1 : r ≤ 1 := _root_.stdSimplex.le_one τ 1
  refine ⟨fun i => (1-r)*t.val i + r*u.val i, fun i => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (t.property.1 i))
      (mul_nonneg h0 (u.property.1 i))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      t.property.2, u.property.2]
    ring

theorem point_val (t u : Point ι) (τ : Point (Fin 2)) (i : ι) :
    (point t u τ).val i = (1-τ.val 1)*t.val i + τ.val 1*u.val i := rfl

noncomputable def piece {j k : ℕ} (q : Point ι → ι) (s : Simplex j (Point ι))
    (v : Fin (k+1) → Fin (j+1)) (time : Fin (k+1) → Fin 2) :
    Simplex k (Point ι) :=
  ⟨fun x => point (s (_root_.stdSimplex.map v x))
    (roundSimplex q s (_root_.stdSimplex.map v x)) (_root_.stdSimplex.map time x), by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have cv := _root_.stdSimplex.continuous_map (S := ℝ) v
    have ct : Continuous (fun x : BarySimplex k => (_root_.stdSimplex.map time x).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) time))
    have cs : Continuous (fun x : BarySimplex k => (s (_root_.stdSimplex.map v x)).val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (s.continuous.comp cv))
    have cr : Continuous (fun x : BarySimplex k =>
        (roundSimplex q s (_root_.stdSimplex.map v x)).val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp ((roundSimplex q s).continuous.comp cv))
    exact show Continuous (fun x : BarySimplex k =>
      (1 - (_root_.stdSimplex.map time x).val 1) * (s (_root_.stdSimplex.map v x)).val i +
      (_root_.stdSimplex.map time x).val 1 * (roundSimplex q s (_root_.stdSimplex.map v x)).val i)
      from ((continuous_const.sub ct).mul cs).add (ct.mul cr)⟩

theorem piece_pre {j k l : ℕ} (q : Point ι → ι) (s : Simplex j (Point ι))
    (v : Fin (k+1) → Fin (j+1)) (time : Fin (k+1) → Fin 2)
    (a : Fin (l+1) → Fin (k+1)) (x : BarySimplex l) :
    piece q s (v ∘ a) (time ∘ a) x =
      piece q s v time (_root_.stdSimplex.map a x) := by
  change point (s (_root_.stdSimplex.map (v ∘ a) x))
    (roundSimplex q s (_root_.stdSimplex.map (v ∘ a) x))
    (_root_.stdSimplex.map (time ∘ a) x) = _
  change _ = point (s (_root_.stdSimplex.map v (_root_.stdSimplex.map a x)))
    (roundSimplex q s (_root_.stdSimplex.map v (_root_.stdSimplex.map a x)))
    (_root_.stdSimplex.map time (_root_.stdSimplex.map a x))
  simp only [_root_.stdSimplex.map_comp_apply]

theorem piece_supported {E : Type*} [PseudoMetricSpace E] (c : ι → E)
    (δ ε : ℝ) (q : Point ι → ι) (hq : ∀ (t : Point ι), ε < t.val (q t))
    {j k : ℕ} (s : Simplex j (Point ι))
    (inside : ∀ x, s x ∈ Carrier c δ)
    (small : ∀ x y i, (s x).val i - (s y).val i < ε)
    (v : Fin (k+1) → Fin (j+1)) (time : Fin (k+1) → Fin 2)
    (x : BarySimplex k) : piece q s v time x ∈ Carrier c δ := by
  let z := _root_.stdSimplex.map v x
  let τ := _root_.stdSimplex.map time x
  obtain ⟨p, hp, coords⟩ := W863CarrierRounding.rounded_segment c δ ε q hq
    s inside small z (τ.val 1) (τ.property.1 1) (_root_.stdSimplex.le_one τ 1)
  have eq : p = piece q s v time x := by
    apply Subtype.ext
    funext i
    exact coords i
  rw [← eq]
  exact hp

end W863CarrierPrism
