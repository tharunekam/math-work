import W57ArcBuckets
import W57LatticeGaps

namespace W57.SharpBuckets

/-- The bin index for arcs of length 13/2 on the radius-D circle. -/
noncomputable def arcBin (D : ℝ) (p : ℂ) : ℕ := ⌊(p.arg + Real.pi) * D / (13 / 2 : ℝ)⌋₊

private theorem ordered_three {α : Type*} {Q : α → Prop} (f : α → ℝ) {x y z : α}
    (hx : Q x) (hy : Q y) (hz : Q z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b c, Q a ∧ Q b ∧ Q c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ f a ≤ f b ∧ f b ≤ f c := by
  rcases le_total (f x) (f y) with h₁ | h₁
  · rcases le_total (f y) (f z) with h₂ | h₂
    · exact ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, h₁, h₂⟩
    · rcases le_total (f x) (f z) with h₃ | h₃
      · exact ⟨x, z, y, hx, hz, hy, hxz, hxy, hyz.symm, h₃, h₂⟩
      · exact ⟨z, x, y, hz, hx, hy, hxz.symm, hyz.symm, hxy, h₃, h₁⟩
  · rcases le_total (f x) (f z) with h₂ | h₂
    · exact ⟨y, x, z, hy, hx, hz, hxy.symm, hyz, hxz, h₁, h₂⟩
    · rcases le_total (f y) (f z) with h₃ | h₃
      · exact ⟨y, z, x, hy, hz, hx, hyz, hxy.symm, hxz.symm, h₃, h₂⟩
      · exact ⟨z, y, x, hz, hy, hx, hyz.symm, hxz.symm, hxy.symm, h₃, h₁⟩

/-- At least 2D distinct sites give three ordered arguments in a single bin.
The two successive chords together are shorter than 13/2. -/
theorem exists_ordered_short_arc (P : Finset ℂ) {D : ℝ} (hD : 34 ≤ D)
    (hcard : 2 * D ≤ (P.card : ℝ)) (hnorm : ∀ z ∈ P, ‖z‖ = D) :
    ∃ i : ℕ, ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P,
      arcBin D x = i ∧ arcBin D y = i ∧ arcBin D z = i ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x.arg ≤ y.arg ∧ y.arg ≤ z.arg ∧
      D * (z.arg - x.arg) < 13 / 2 ∧ dist x y + dist y z < 13 / 2 := by
  classical
  let t : ℕ := ⌈97 * D / 100⌉₊
  let coord (z : ℂ) : ℝ := (z.arg + Real.pi) * D / (13 / 2 : ℝ)
  have hDpos : 0 < D := by linarith
  have hcoord (z : ℂ) : 0 ≤ coord z := by
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg (by linarith [Complex.neg_pi_lt_arg z]) hDpos.le
  have hmap (z : ℂ) (_ : z ∈ P) : arcBin D z ∈ Finset.range t := by
    apply Finset.mem_range.mpr
    apply (Nat.floor_lt (hcoord z)).mpr
    have hang : z.arg + Real.pi < (1261 : ℝ) / 200 := by
      linarith [Complex.arg_le_pi z, Real.pi_lt_d2]
    have hmul := mul_lt_mul_of_pos_right hang hDpos
    have hceil : 97 * D / 100 ≤ (t : ℝ) := Nat.le_ceil _
    dsimp only [coord]
    nlinarith only [hmul, hceil]
  have ht : (t : ℝ) < D := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 97 * D / 100 by positivity)
    change (⌈97 * D / 100⌉₊ : ℝ) < D
    linarith
  have hc : (Finset.range t).card * 2 < P.card := by
    rw [Finset.card_range]
    have hr : (t : ℝ) * 2 < (P.card : ℝ) := by linarith
    exact_mod_cast hr
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := P) (t := Finset.range t) (f := arcBin D) hmap hc
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card.mp hi
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, harg₁, harg₂⟩ :=
    ordered_three (Q := fun a => a ∈ P.filter (fun b => arcBin D b = i))
      Complex.arg hp hq hr hpq hpr hqr
  obtain ⟨hxP, hxi⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyP, hyi⟩ := Finset.mem_filter.mp hy
  obtain ⟨hzP, hzi⟩ := Finset.mem_filter.mp hz
  have hlow : (arcBin D x : ℝ) ≤ coord x := Nat.floor_le (hcoord x)
  have hhigh : coord z < (arcBin D z : ℝ) + 1 := Nat.lt_floor_add_one (coord z)
  rw [hxi] at hlow
  rw [hzi] at hhigh
  dsimp only [coord] at hlow hhigh
  have hspan : D * (z.arg - x.arg) < 13 / 2 := by nlinarith only [hlow, hhigh]
  have hdist₁ := ArcBuckets.dist_le_radius_mul_arg_sub (hnorm y hyP) (hnorm x hxP)
  have hdist₂ := ArcBuckets.dist_le_radius_mul_arg_sub (hnorm z hzP) (hnorm y hyP)
  rw [dist_comm y x, abs_of_nonneg (sub_nonneg.mpr harg₁)] at hdist₁
  rw [dist_comm z y, abs_of_nonneg (sub_nonneg.mpr harg₂)] at hdist₂
  exact ⟨i, x, hxP, y, hyP, z, hzP, hxi, hyi, hzi, hxy, hxz, hyz,
    harg₁, harg₂, hspan, by nlinarith only [hdist₁, hdist₂, hspan]⟩

/-- With a fixed sum of two successive chords their product is maximal when
equal. The third chord is at most that sum. -/
theorem chord_product_le_of_sum {x y z : ℂ} {L : ℝ}
    (hsum : dist x y + dist y z ≤ L) :
    dist x y * dist y z * dist z x ≤ L ^ 3 / 4 := by
  have hnn : 0 ≤ dist x y + dist y z := add_nonneg dist_nonneg dist_nonneg
  have hL : 0 ≤ L := hnn.trans hsum
  have hsq := mul_le_mul hsum hsum hnn hL
  have hpair : dist x y * dist y z ≤ L ^ 2 / 4 := by
    nlinarith only [hsq, sq_nonneg (dist x y - dist y z)]
  have hthird : dist z x ≤ L := by
    rw [dist_comm z x]
    exact (dist_triangle x y z).trans hsum
  calc
    _ ≤ (L ^ 2 / 4) * L := mul_le_mul hpair hthird dist_nonneg (by positivity)
    _ = _ := by ring

/-- A determinant gap on distinct triples bounds the radius. -/
theorem radius_le_of_det_gap (P : Finset ℂ) {D δ : ℝ} (hD : 34 ≤ D) (hδ : 0 < δ)
    (hcard : 2 * D ≤ (P.card : ℝ)) (hnorm : ∀ z ∈ P, ‖z‖ = D)
    (hgap : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
      δ ≤ |Circumcircle.det (y - x) (z - x)|) :
    D ≤ (13 / 2 : ℝ) ^ 3 / (8 * δ) := by
  obtain ⟨_, x, hx, y, hy, z, hz, _, _, _, hxy, hxz, hyz, _, _, _, hsum⟩ :=
    exists_ordered_short_arc P hD hcard hnorm
  have hident := Circumcircle.chord_product
    ((hnorm y hy).trans (hnorm x hx).symm) ((hnorm z hz).trans (hnorm x hx).symm)
  rw [hnorm x hx] at hident
  have hlo := mul_le_mul_of_nonneg_left (hgap x hx y hy z hz hxy hxz hyz)
    (show 0 ≤ 2 * D by linarith)
  rw [hident] at hlo
  have hhi := chord_product_le_of_sum hsum.le
  apply (le_div_iff₀ (by positivity : 0 < 8 * δ)).2
  nlinarith only [hlo.trans hhi]

/-- If all circle sites lie in a lattice coset of covolume at least √3/2,
even the radii below the bin counting threshold obey this numerical bound. -/
theorem lattice_radius_lt (P : Finset ℂ) {D : ℝ} {o s t : ℂ}
    (hcard : 2 * D ≤ (P.card : ℝ)) (hnorm : ∀ z ∈ P, ‖z‖ = D)
    (hcoset : ∀ p ∈ (P : Set ℂ), ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hcov : Real.sqrt 3 / 2 ≤ |Circumcircle.det s t|) : D < 39.65 := by
  by_cases hD : 34 ≤ D
  · have hroot : (433 : ℝ) / 250 < Real.sqrt 3 := by
      by_contra! h
      have hsq := mul_le_mul h h (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 433 / 250)
      nlinarith only [hsq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hdet : (433 : ℝ) / 500 ≤ |Circumcircle.det s t| := by linarith
    have hpos : 0 < |Circumcircle.det s t| := by linarith
    have h := radius_le_of_det_gap P hD hpos hcard hnorm (by
      intro x hx y hy z hz hxy hxz hyz
      have hn := Circumcircle.abs_det_pos ((hnorm y hy).trans (hnorm x hx).symm)
        ((hnorm z hz).trans (hnorm x hx).symm) hxy hyz hxz.symm
      exact Circumcircle.lattice_triangle_det_gap hcoset hx hy hz (abs_pos.mp hn))
    have hup := (le_div_iff₀ (by positivity : 0 < 8 * |Circumcircle.det s t|)).1 h
    have hlo := mul_le_mul_of_nonneg_left hdet (show 0 ≤ 8 * D by linarith)
    nlinarith only [hlo, hup]
  · linarith

end W57.SharpBuckets

#print axioms W57.SharpBuckets.lattice_radius_lt
