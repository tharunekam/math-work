import W57NearUnitLens
import W57TrianglePacking

open Finset
open scoped Classical

namespace W57.NearUnitLens

/-- The boundary loss bounds the deficit in a disjoint collection of short triangles. -/
theorem packing_budget {D δ n e t : ℝ} (hδ : 0 ≤ δ)
    (harea : (3*n-e)*lensDrop δ*D^2 ≤ n*(2*D+2*radius))
    (hdelete : e ≤ 2*n+9*t) :
    (n-9*t)*lensDrop δ*D^2 ≤ n*(2*D+2*radius) := by
  have hl : 0 ≤ lensDrop δ :=
    (mul_nonneg (Real.sqrt_nonneg _) hδ).trans (lensDrop_lower hδ)
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hdelete] : n-9*t ≤ 3*n-e) hl)
    (sq_nonneg D)).trans harea

theorem packing_fraction_of_gap {D δ n t α : ℝ} (hn : 0 < n) (hδ : 0 ≤ δ)
    (hbudget : (n-9*t)*lensDrop δ*D^2 ≤ n*(2*D+2*radius))
    (hgap : 2*D+2*radius < (1-9*α)*lensDrop δ*D^2) : α*n < t := by
  have hl : 0 ≤ lensDrop δ :=
    (mul_nonneg (Real.sqrt_nonneg _) hδ).trans (lensDrop_lower hδ)
  by_contra! hfail
  have hdef : (1-9*α)*n ≤ n-9*t := by nlinarith only [hfail]
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdef hl) (sq_nonneg D)
  have hlt := mul_lt_mul_of_pos_left hgap hn
  nlinarith only [hle,hlt,hbudget]

/-- An explicit finite test for any target fraction below one ninth. -/
theorem packing_fraction_of_product {D δ n t α : ℝ} (hn : 0 < n)
    (hD : 0 < D) (hD' : 2*radius ≤ D) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/20)
    (hα : α < 1/9) (hproduct : 25/4 < (1-9*α)*(D*δ))
    (hbudget : (n-9*t)*lensDrop δ*D^2 ≤ n*(2*D+2*radius)) : α*n < t := by
  apply packing_fraction_of_gap hn hδ hbudget
  have hpos : 0 ≤ 1-9*α := by linarith
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (lensDrop_ge_twelve_over_25 hδ hδ') hpos) (sq_nonneg D)
  have hx := mul_lt_mul_of_pos_right hproduct hD
  nlinarith only [hx,hD',hle]

/-- For a fixed inverse-diameter scale C/D, any fraction strictly below
    (1-2√3/C)/9 is eventually attained. The hypothesis is in division-free form. -/
theorem eventual_packing_fraction {C α : ℝ} (hC : 0 < C)
    (hslack : 2 < radius*((1-9*α)*C)) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀, 0 ≤ C/D ∧ C/D ≤ 1/20 ∧
      ∀ n t : ℝ, 0 < n →
        (n-9*t)*lensDrop (C/D)*D^2 ≤ n*(2*D+2*radius) → α*n < t := by
  have hr : 0 < radius := by unfold radius; positivity
  have hr2 : radius^2 = 1/3 := by
    unfold radius
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  let w := (1-9*α)*C
  change 2 < radius*w at hslack
  have hw : 0 < w := by
    by_contra! h
    linarith only [mul_nonpos_of_nonneg_of_nonpos hr.le h,hslack]
  have hα : 0 < 1-9*α := by
    by_contra! h
    have hs := mul_nonpos_of_nonpos_of_nonneg h hC.le
    change 0 < (1-9*α)*C at hw
    exact (not_lt_of_ge hs) hw
  have hq : 2/w < radius := (div_lt_iff₀ hw).mpr hslack
  let b := (2/w+radius)/2
  have hb₁ : 2/w < b := by dsimp [b]; linarith
  have hb₂ : b < radius := by dsimp [b]; linarith
  have hb : 0 < b := lt_trans (by positivity) hb₁
  have hbsq := (sq_lt_sq₀ hb.le hr.le).mpr hb₂
  let u := min (1/20 : ℝ) ((1/3-b^2)/3)
  have hu : 0 < u := lt_min (by norm_num) (by linarith only [hbsq,hr2])
  have hgain : 0 < b*w-2 := by linarith only [(div_lt_iff₀ hw).mp hb₁]
  refine ⟨max 1 (max (C/u) (1+2*radius/(b*w-2))),?_⟩
  intro D hD
  have hd1 : (1:ℝ) ≤ D := (le_max_left _ _).trans hD
  have hd2 := (le_max_left (C/u) (1+2*radius/(b*w-2))).trans ((le_max_right _ _).trans hD)
  have hd3 := (le_max_right (C/u) (1+2*radius/(b*w-2))).trans ((le_max_right _ _).trans hD)
  have hpos : 0 < D := by linarith
  have hδ : 0 ≤ C/D := by positivity
  have hδu : C/D ≤ u := (div_le_iff₀ hpos).mpr (by linarith only [(div_le_iff₀ hu).mp hd2])
  have hδ' := hδu.trans (min_le_right (1/20 : ℝ) ((1/3-b^2)/3))
  have hsmall : C/D ≤ 1/20 := hδu.trans (min_le_left _ _)
  have hc : b ≤ chord (1+C/D) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hδ',mul_nonneg hδ (show 0 ≤ 1-C/D by linarith only [hsmall])]
  have hdisc := (mul_le_mul_of_nonneg_right hc hδ).trans (lensDrop_lower hδ)
  have hmont := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdisc hα.le) (sq_nonneg D)
  have heq : (1-9*α)*(b*(C/D))*D^2 = b*w*D := by dsimp [w]; field_simp <;> ring
  rw [heq] at hmont
  have hfrac : 2*radius/(b*w-2) < D := by linarith only [hd3]
  have hend := (div_lt_iff₀ hgain).mp hfrac
  have hgap : 2*D+2*radius < (1-9*α)*lensDrop (C/D)*D^2 :=
    (by nlinarith only [hend] : 2*D+2*radius < b*w*D).trans_le hmont
  exact ⟨hδ,hsmall,fun _ _ hn hbudget => packing_fraction_of_gap hn hδ hbudget hgap⟩

/-- For an arbitrary finite graph the edge deletion theorem produces an actual
disjoint family satisfying the geometric budget at the chosen tolerance. -/
theorem graph_packing_budget {α : Type*} [DecidableEq α] (E : Finset (Finset α))
    (A : Finset α) (D δ : ℝ) (hδ : 0 ≤ δ)
    (degree : ∀ v, (E.filter (v ∈ ·)).card ≤ 6)
    (sparse : ∀ V ⊆ A, (∀ T ⊆ V, ¬W57.TrianglePacking.triangle E T) →
      (W57.TrianglePacking.internal E V).card ≤ 2*V.card)
    (harea : (3*(A.card:ℝ)-(W57.TrianglePacking.internal E A).card)*lensDrop δ*D^2 ≤
      A.card*(2*D+2*radius)) :
    ∃ ts : List (Finset α), ts.Pairwise Disjoint ∧
      (∀ T ∈ ts, T ⊆ A ∧ W57.TrianglePacking.triangle E T) ∧
      ((A.card:ℝ)-9*ts.length)*lensDrop δ*D^2 ≤ A.card*(2*D+2*radius) := by
  obtain ⟨ts,hp,ht,he⟩ := W57.TrianglePacking.disjoint_triangles E A degree sparse
  exact ⟨ts,hp,ht,packing_budget hδ harea (by exact_mod_cast he)⟩

#print axioms graph_packing_budget
#print axioms packing_fraction_of_product
#print axioms eventual_packing_fraction

end W57.NearUnitLens
