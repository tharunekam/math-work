import Mathlib

namespace Erdos132.SimpleRootProfile

open Set

/-- A finite family of strict inequalities survives in a common metric ball. -/
theorem positive_ball {X I : Type*} [PseudoMetricSpace X]
    (s : Finset I) (g : I → X → ℝ) (x : X)
    (cont : ∀ i ∈ s, ContinuousAt (g i) x)
    (pos : ∀ i ∈ s, 0 < g i x) :
    ∃ r : ℝ, 0 < r ∧ ∀ y : X, dist y x < r → ∀ i ∈ s, 0 < g i y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r, hr, hball⟩ := ih
      (fun j hj => cont j (Finset.mem_insert_of_mem hj))
      (fun j hj => pos j (Finset.mem_insert_of_mem hj))
    have hp := pos i (Finset.mem_insert_self i s)
    obtain ⟨d, hd, hclose⟩ := Metric.continuousAt_iff.mp
      (cont i (Finset.mem_insert_self i s)) (g i x) hp
    refine ⟨min r d, lt_min hr hd, ?_⟩
    intro y hy j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have h := hclose (hy.trans_le (min_le_right _ _))
      rw [Real.dist_eq] at h
      have hh := (abs_lt.mp h).1
      linarith
    · exact hball y (hy.trans_le (min_le_left _ _)) j hj

/-- Rational scalars are dense, with an explicit metric witness. -/
theorem rational_dense : DenseRange (fun q : ℚ => (q : ℝ)) := by
  apply Metric.denseRange_iff.mpr
  intro x r hr
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show x-r < x+r by linarith)
  refine ⟨q, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Simultaneous rational specialization of any finite parameter tuple. -/
theorem rational_tuple_dense (σ : Type*) [Fintype σ] :
    DenseRange (fun q : σ → ℚ => fun i => (q i : ℝ)) := by
  classical
  apply Metric.denseRange_iff.mpr
  intro x r hr
  have h : ∀ i : σ, ∃ q : ℚ, dist (x i) (q : ℝ) < r :=
    fun i => rational_dense.exists_dist_lt (x i) hr
  choose q hq using h
  exact ⟨q, (dist_pi_lt_iff hr).mpr hq⟩

/-- The local factor of a simple zero may be assumed positive after changing
the sign of the defining equation. A parameter in any dense range then has a nearby
real zero retaining any prescribed finite family of strict inequalities. -/
theorem dense_parameter {X T I : Type*} [PseudoMetricSpace X]
    (φ : T → X) (dense : DenseRange φ) (s : Finset I)
    (F : X × ℝ → ℝ) (G : I → X × ℝ → ℝ)
    (a : X) (b : ℝ) (g : ℝ → ℝ)
    (hF : Continuous F) (hG : ∀ i ∈ s, Continuous (G i))
    (hp : ∀ i ∈ s, 0 < G i (a,b))
    (hg : ContinuousAt g b) (hgpos : 0 < g b)
    (factor : ∀ z, F (a,z) = (z-b)*g z) :
    ∃ q : T, ∃ z : ℝ, F (φ q,z) = 0 ∧
      ∀ i ∈ s, 0 < G i (φ q,z) := by
  obtain ⟨r, hr, hball⟩ := positive_ball s G (a,b)
    (fun i hi => (hG i hi).continuousAt) hp
  obtain ⟨d, hd, hclose⟩ := Metric.continuousAt_iff.mp hg (g b) hgpos
  let e := min r d / 2
  have he : 0 < e := half_pos (lt_min hr hd)
  have her : e < r := by
    dsimp [e]
    linarith [min_le_left r d]
  have hed : e < d := by
    dsimp [e]
    linarith [min_le_right r d]
  let l := b-e
  let u := b+e
  have hlu : l < u := by dsimp [l,u]; linarith
  have gl : 0 < g l := by
    have h : dist l b < d := by
      rw [Real.dist_eq, show l-b = -e by dsimp [l]; ring, abs_neg, abs_of_pos he]
      exact hed
    have hc := hclose h
    rw [Real.dist_eq] at hc
    linarith [(abs_lt.mp hc).1]
  have gu : 0 < g u := by
    have h : dist u b < d := by
      rw [Real.dist_eq, show u-b = e by dsimp [u]; ring, abs_of_pos he]
      exact hed
    have hc := hclose h
    rw [Real.dist_eq] at hc
    linarith [(abs_lt.mp hc).1]
  have fl : F (a,l) < 0 := by
    rw [factor]
    exact mul_neg_of_neg_of_pos (by dsimp [l]; linarith) gl
  have fu : 0 < F (a,u) := by
    rw [factor]
    exact mul_pos (by dsimp [u]; linarith) gu
  obtain ⟨dl, hdl, hl⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt F (a,l) from hF.continuousAt) (-F (a,l)) (neg_pos.mpr fl)
  obtain ⟨du, hdu, hu⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt F (a,u) from hF.continuousAt) (F (a,u)) fu
  let t := min r (min dl du)
  have ht : 0 < t := lt_min hr (lt_min hdl hdu)
  obtain ⟨q, hq'⟩ := dense.exists_dist_lt a ht
  have hq : dist (φ q) a < t := by
    rw [dist_comm]
    exact hq'
  have leftClose : dist (φ q,l) (a,l) < dl := by
    change max (dist (φ q) a) (dist l l) < dl
    rw [dist_self, max_lt_iff]
    exact ⟨hq.trans_le ((min_le_right r (min dl du)).trans (min_le_left dl du)), hdl⟩
  have rightClose : dist (φ q,u) (a,u) < du := by
    change max (dist (φ q) a) (dist u u) < du
    rw [dist_self, max_lt_iff]
    exact ⟨hq.trans_le ((min_le_right r (min dl du)).trans (min_le_right dl du)), hdu⟩
  have fql : F (φ q,l) < 0 := by
    have hc := hl leftClose
    rw [Real.dist_eq] at hc
    linarith [(abs_lt.mp hc).2]
  have fqu : 0 < F (φ q,u) := by
    have hc := hu rightClose
    rw [Real.dist_eq] at hc
    linarith [(abs_lt.mp hc).1]
  have hc : Continuous (fun z : ℝ => F (φ q,z)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc hlu.le hc.continuousOn
    (show 0 ∈ Icc (F (φ q,l)) (F (φ q,u)) from ⟨fql.le,fqu.le⟩)
  refine ⟨q,z,hzero, hball (φ q,z) ?_⟩
  change max (dist (φ q) a) (dist z b) < r
  rw [max_lt_iff]
  refine ⟨hq.trans_le (min_le_left r (min dl du)), ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hh := hz.1
    dsimp [l] at hh
    linarith
  · have hh := hz.2
    dsimp [u] at hh
    linarith

/-- Either sign of the local simple-root factor is permitted. -/
theorem dense_parameter_nonzero {X T I : Type*} [PseudoMetricSpace X]
    (φ : T → X) (dense : DenseRange φ) (s : Finset I)
    (F : X × ℝ → ℝ) (G : I → X × ℝ → ℝ) (a : X) (b : ℝ) (g : ℝ → ℝ)
    (hF : Continuous F) (hG : ∀ i ∈ s, Continuous (G i))
    (hp : ∀ i ∈ s, 0 < G i (a,b))
    (hg : ContinuousAt g b) (hgnz : g b ≠ 0)
    (factor : ∀ z, F (a,z) = (z-b)*g z) :
    ∃ q : T, ∃ z : ℝ, F (φ q,z) = 0 ∧ ∀ i ∈ s, 0 < G i (φ q,z) := by
  rcases lt_or_gt_of_ne hgnz with hneg | hpos
  · obtain ⟨q,z,hroot,hstrict⟩ := dense_parameter φ dense s
      (fun x => -F x) G a b (fun z => -g z) hF.neg hG hp hg.neg
      (neg_pos.mpr hneg) (by intro z; rw [factor]; ring)
    refine ⟨q,z,?_,hstrict⟩
    linarith
  · exact dense_parameter φ dense s F G a b g hF hG hp hg hpos factor

theorem rational_parameter {I : Type*} (s : Finset I)
    (F : ℝ × ℝ → ℝ) (G : I → ℝ × ℝ → ℝ)
    (a b : ℝ) (g : ℝ → ℝ)
    (hF : Continuous F) (hG : ∀ i ∈ s, Continuous (G i))
    (hp : ∀ i ∈ s, 0 < G i (a,b))
    (hg : ContinuousAt g b) (hgpos : 0 < g b)
    (factor : ∀ z, F (a,z) = (z-b)*g z) :
    ∃ q : ℚ, ∃ z : ℝ, F ((q : ℝ),z) = 0 ∧
      ∀ i ∈ s, 0 < G i ((q : ℝ),z) :=
  dense_parameter (fun q : ℚ => (q : ℝ)) rational_dense s F G a b g hF hG hp hg hgpos factor

/-- Exact finite order and equality profile transfer. Equalities must be
identities on the chosen root branch, not merely accidental at the initial
parameter. The rational polynomial condition makes the new root algebraic. -/
theorem exact_profile {E : Type*} [Fintype E]
    (F : ℝ × ℝ → ℝ) (D : E → ℝ × ℝ → ℝ)
    (a b : ℝ) (g : ℝ → ℝ)
    (hF : Continuous F) (hD : ∀ i, Continuous (D i))
    (hg : ContinuousAt g b) (hgpos : 0 < g b)
    (factor : ∀ z, F (a,z) = (z-b)*g z)
    (identity : ∀ i j, D i (a,b) = D j (a,b) →
      ∀ x, F x = 0 → D i x = D j x)
    (polynomial : ∀ q : ℚ, ∃ p : Polynomial ℚ, p ≠ 0 ∧
      ∀ z, F ((q : ℝ),z) = Polynomial.eval₂ (algebraMap ℚ ℝ) z p) :
    ∃ q : ℚ, ∃ z : ℝ, ∃ p : Polynomial ℚ, p ≠ 0 ∧
      Polynomial.eval₂ (algebraMap ℚ ℝ) z p = 0 ∧
      F ((q : ℝ),z) = 0 ∧
      (∀ i j, (D i ((q : ℝ),z) < D j ((q : ℝ),z)) ↔ D i (a,b) < D j (a,b)) ∧
      (∀ i j, (D i ((q : ℝ),z) = D j ((q : ℝ),z)) ↔ D i (a,b) = D j (a,b)) := by
  classical
  let s : Finset (E × E) := Finset.univ.filter fun ij => D ij.1 (a,b) < D ij.2 (a,b)
  let G : E × E → ℝ × ℝ → ℝ := fun ij x => D ij.2 x - D ij.1 x
  have hG : ∀ i ∈ s, Continuous (G i) := fun i _ => (hD i.2).sub (hD i.1)
  have hp : ∀ i ∈ s, 0 < G i (a,b) := by
    intro i hi
    exact sub_pos.mpr (Finset.mem_filter.mp hi).2
  obtain ⟨q,z,hroot,hpos⟩ := rational_parameter s F G a b g hF hG hp hg hgpos factor
  obtain ⟨p,hp0,hpEval⟩ := polynomial q
  have ltForward (i j : E) (h : D i (a,b) < D j (a,b)) :
      D i ((q : ℝ),z) < D j ((q : ℝ),z) :=
    sub_pos.mp (hpos (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have eqForward (i j : E) (h : D i (a,b) = D j (a,b)) :
      D i ((q : ℝ),z) = D j ((q : ℝ),z) := identity i j h _ hroot
  refine ⟨q,z,p,hp0,(hpEval z).symm.trans hroot,hroot,?_,?_⟩
  · intro i j
    refine ⟨?_,ltForward i j⟩
    intro h
    rcases lt_trichotomy (D i (a,b)) (D j (a,b)) with hlt | heq | hgt
    · exact hlt
    · exact False.elim ((ne_of_lt h) (eqForward i j heq))
    · exact False.elim ((not_lt_of_ge (ltForward j i hgt).le) h)
  · intro i j
    refine ⟨?_,eqForward i j⟩
    intro h
    rcases lt_trichotomy (D i (a,b)) (D j (a,b)) with hlt | heq | hgt
    · exact False.elim ((ne_of_lt (ltForward i j hlt)) h)
    · exact heq
    · exact False.elim ((ne_of_lt (ltForward j i hgt)) h.symm)

/-- Clearing denominators in a polynomial divisibility relation preserves the
corresponding identity at every root at which the cleared factor is nonzero. -/
theorem guarded_identity {X : Type*} (F U V H Q : X → ℝ) (x : X)
    (relation : ∀ y, H y * (U y - V y) = Q y * F y)
    (root : F x = 0) (guard : 0 < (H x)^2) : U x = V x := by
  have hn : H x ≠ 0 := by
    intro h
    simp [h] at guard
  have h := relation x
  rw [root, mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)

/-- Finite-profile specialization with simultaneous strict denominator and
leading-coefficient guards. In particular, take X to be a finite real
coordinate tuple and T its rational tuples, using rational_tuple_dense. -/
theorem exact_profile_guarded {X T J E : Type*} [PseudoMetricSpace X]
    [Fintype J] [Fintype E] (φ : T → X) (dense : DenseRange φ)
    (F : X × ℝ → ℝ) (D : E → X × ℝ → ℝ) (guard : J → X × ℝ → ℝ)
    (a : X) (b : ℝ) (g : ℝ → ℝ)
    (hF : Continuous F) (hD : ∀ i, Continuous (D i))
    (hc : ∀ j, Continuous (guard j)) (hg0 : ∀ j, 0 < guard j (a,b))
    (hg : ContinuousAt g b) (hgnz : g b ≠ 0)
    (factor : ∀ z, F (a,z) = (z-b)*g z)
    (identity : ∀ i j, D i (a,b) = D j (a,b) →
      ∀ x, F x = 0 → (∀ k, 0 < guard k x) → D i x = D j x)
    (polynomial : ∀ q : T, ∀ z : ℝ, (∀ k, 0 < guard k (φ q,z)) →
      ∃ p : Polynomial ℚ, p ≠ 0 ∧
      ∀ w, F (φ q,w) = Polynomial.eval₂ (algebraMap ℚ ℝ) w p) :
    ∃ q : T, ∃ z : ℝ, ∃ p : Polynomial ℚ, p ≠ 0 ∧
      Polynomial.eval₂ (algebraMap ℚ ℝ) z p = 0 ∧
      F (φ q,z) = 0 ∧ (∀ k, 0 < guard k (φ q,z)) ∧
      (∀ i j, (D i (φ q,z) < D j (φ q,z)) ↔ D i (a,b) < D j (a,b)) ∧
      (∀ i j, (D i (φ q,z) = D j (φ q,z)) ↔ D i (a,b) = D j (a,b)) := by
  classical
  let select : Sum J (E × E) → Prop := fun i =>
    match i with
    | .inl _ => True
    | .inr ij => D ij.1 (a,b) < D ij.2 (a,b)
  let s : Finset (Sum J (E × E)) := Finset.univ.filter select
  let G : Sum J (E × E) → X × ℝ → ℝ := fun i =>
    match i with
    | .inl j => guard j
    | .inr ij => fun x => D ij.2 x - D ij.1 x
  have hG : ∀ i ∈ s, Continuous (G i) := by
    intro i hi
    cases i with
    | inl j => exact hc j
    | inr ij => exact (hD ij.2).sub (hD ij.1)
  have hp : ∀ i ∈ s, 0 < G i (a,b) := by
    intro i hi
    cases i with
    | inl j => exact hg0 j
    | inr ij =>
      have h : D ij.1 (a,b) < D ij.2 (a,b) :=
        (Finset.mem_filter.mp hi).2
      exact sub_pos.mpr h
  obtain ⟨q,z,hroot,hpos⟩ := dense_parameter_nonzero φ dense s F G a b g hF hG hp hg hgnz factor
  have hguard : ∀ k, 0 < guard k (φ q,z) := by
    intro k
    exact hpos (.inl k) (by simp [s,select])
  obtain ⟨p,hp0,hpEval⟩ := polynomial q z hguard
  have ltForward (i j : E) (h : D i (a,b) < D j (a,b)) :
      D i (φ q,z) < D j (φ q,z) :=
    sub_pos.mp (hpos (.inr (i,j)) (by simpa [s,select] using h))
  have eqForward (i j : E) (h : D i (a,b) = D j (a,b)) :
      D i (φ q,z) = D j (φ q,z) := identity i j h _ hroot hguard
  refine ⟨q,z,p,hp0,(hpEval z).symm.trans hroot,hroot,hguard,?_,?_⟩
  · intro i j
    refine ⟨?_,ltForward i j⟩
    intro h
    rcases lt_trichotomy (D i (a,b)) (D j (a,b)) with hlt | heq | hgt
    · exact hlt
    · exact False.elim ((ne_of_lt h) (eqForward i j heq))
    · exact False.elim ((not_lt_of_ge (ltForward j i hgt).le) h)
  · intro i j
    refine ⟨?_,eqForward i j⟩
    intro h
    rcases lt_trichotomy (D i (a,b)) (D j (a,b)) with hlt | heq | hgt
    · exact False.elim ((ne_of_lt (ltForward i j hlt)) h)
    · exact heq
    · exact False.elim ((ne_of_lt (ltForward j i hgt)) h.symm)

end Erdos132.SimpleRootProfile

#print axioms Erdos132.SimpleRootProfile.positive_ball
#print axioms Erdos132.SimpleRootProfile.rational_parameter
#print axioms Erdos132.SimpleRootProfile.exact_profile

#print axioms Erdos132.SimpleRootProfile.rational_dense
#print axioms Erdos132.SimpleRootProfile.rational_tuple_dense
#print axioms Erdos132.SimpleRootProfile.dense_parameter
#print axioms Erdos132.SimpleRootProfile.dense_parameter_nonzero
#print axioms Erdos132.SimpleRootProfile.guarded_identity
#print axioms Erdos132.SimpleRootProfile.exact_profile_guarded
