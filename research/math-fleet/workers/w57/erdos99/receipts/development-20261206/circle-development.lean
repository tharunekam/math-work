import Mathlib



namespace W57.Circumcircle

/-- The signed determinant of two planar vectors in complex coordinates. -/
noncomputable def det (p q : ℂ) : ℝ := p.re * q.im - p.im * q.re

private theorem coordinate_identity (a b x y s t : ℝ)
    (hw : (a + x) ^ 2 + (b + y) ^ 2 = a ^ 2 + b ^ 2)
    (hv : (a + s) ^ 2 + (b + t) ^ 2 = a ^ 2 + b ^ 2) :
    4 * (a ^ 2 + b ^ 2) * (x * t - y * s) ^ 2 =
      (x ^ 2 + y ^ 2) * ((x - s) ^ 2 + (y - t) ^ 2) * (s ^ 2 + t ^ 2) := by
  have hx : (x ^ 2 + y ^ 2) * t - (s ^ 2 + t ^ 2) * y =
      -2 * a * (x * t - y * s) := by
    linear_combination t * hw - y * hv
  have hy : x * (s ^ 2 + t ^ 2) - s * (x ^ 2 + y ^ 2) =
      -2 * b * (x * t - y * s) := by
    linear_combination x * hv - s * hw
  calc
    _ = (-2 * a * (x * t - y * s)) ^ 2 + (-2 * b * (x * t - y * s)) ^ 2 := by ring
    _ = ((x ^ 2 + y ^ 2) * t - (s ^ 2 + t ^ 2) * y) ^ 2 +
        (x * (s ^ 2 + t ^ 2) - s * (x ^ 2 + y ^ 2)) ^ 2 := by rw [hx, hy]
    _ = _ := by ring

private theorem norm_sq_coords (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem dist_sq_coords (z w : ℂ) :
    dist z w ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]

/-- The product of the three chord lengths equals twice the radius times the
absolute determinant. The identity also allows coincident points. -/
theorem chord_product {z w v : ℂ} (hw : ‖w‖ = ‖z‖) (hv : ‖v‖ = ‖z‖) :
    2 * ‖z‖ * |det (w - z) (v - z)| = dist z w * dist w v * dist v z := by
  have hw' : w.re ^ 2 + w.im ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← norm_sq_coords w, ← norm_sq_coords z, hw]
  have hv' : v.re ^ 2 + v.im ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← norm_sq_coords v, ← norm_sq_coords z, hv]
  have hcoords := coordinate_identity z.re z.im (w.re - z.re) (w.im - z.im)
    (v.re - z.re) (v.im - z.im)
    (by convert hw' using 1 <;> ring) (by convert hv' using 1 <;> ring)
  have hsquare : (2 * ‖z‖ * |det (w - z) (v - z)|) ^ 2 =
      (dist z w * dist w v * dist v z) ^ 2 := by
    simp only [mul_pow, sq_abs, norm_sq_coords, dist_sq_coords, det, Complex.sub_re,
      Complex.sub_im]
    linear_combination hcoords
  calc
    _ = Real.sqrt ((2 * ‖z‖ * |det (w - z) (v - z)|) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm
    _ = Real.sqrt ((dist z w * dist w v * dist v z) ^ 2) := congrArg Real.sqrt hsquare
    _ = _ := Real.sqrt_sq (by positivity)

/-- Three distinct points of one circle have a nonzero planar determinant. -/
theorem abs_det_pos {z w v : ℂ} (hw : ‖w‖ = ‖z‖) (hv : ‖v‖ = ‖z‖)
    (hzw : z ≠ w) (hwv : w ≠ v) (hvz : v ≠ z) : 0 < |det (w - z) (v - z)| := by
  by_contra! h
  have hzero := le_antisymm h (abs_nonneg (det (w - z) (v - z)))
  have hprod := chord_product hw hv
  rw [hzero, mul_zero] at hprod
  exact (ne_of_gt (mul_pos (mul_pos (dist_pos.mpr hzw) (dist_pos.mpr hwv))
    (dist_pos.mpr hvz))) hprod.symm

/-- Bounds on the three chord lengths and a determinant gap give a radius bound. -/
theorem radius_le_of_chord_bounds {z w v : ℂ} {A B C δ : ℝ}
    (hw : ‖w‖ = ‖z‖) (hv : ‖v‖ = ‖z‖)
    (hzw : dist z w ≤ A) (hwv : dist w v ≤ B) (hvz : dist v z ≤ C)
    (hδ : 0 < δ) (hgap : δ ≤ |det (w - z) (v - z)|) :
    ‖z‖ ≤ A * B * C / (2 * δ) := by
  have hA : 0 ≤ A := dist_nonneg.trans hzw
  have hB : 0 ≤ B := dist_nonneg.trans hwv
  have htwo : dist z w * dist w v ≤ A * B :=
    mul_le_mul hzw hwv dist_nonneg hA
  have hprod : dist z w * dist w v * dist v z ≤ A * B * C :=
    mul_le_mul htwo hvz dist_nonneg (mul_nonneg hA hB)
  have harea : 2 * ‖z‖ * δ ≤ 2 * ‖z‖ * |det (w - z) (v - z)| :=
    mul_le_mul_of_nonneg_left hgap (by positivity)
  rw [chord_product hw hv] at harea
  apply (le_div_iff₀ (by positivity : 0 < 2 * δ)).2
  nlinarith only [harea.trans hprod]

/-- Two consecutive chords of length at most L suffice to bound the radius by L³/δ. -/
theorem radius_le_of_short_chords {z w v : ℂ} {L δ : ℝ}
    (hw : ‖w‖ = ‖z‖) (hv : ‖v‖ = ‖z‖)
    (hzw : dist z w ≤ L) (hwv : dist w v ≤ L)
    (hδ : 0 < δ) (hgap : δ ≤ |det (w - z) (v - z)|) :
    ‖z‖ ≤ L ^ 3 / δ := by
  have hvz : dist v z ≤ 2 * L := by
    rw [dist_comm v z]
    linarith only [dist_triangle z w v, hzw, hwv]
  have hr := radius_le_of_chord_bounds hw hv hzw hwv hvz hδ hgap
  have hpos : 0 < 2 * δ := by positivity
  have hmul := (le_div_iff₀ hpos).1 hr
  apply (le_div_iff₀ hδ).2
  nlinarith only [hmul]

end W57.Circumcircle

#print axioms W57.Circumcircle.chord_product
#print axioms W57.Circumcircle.radius_le_of_chord_bounds







/-! A circle of radius D with at least 2D marked points has a bounded cluster
of three. Measuring the argument in bins of fixed arc length makes the
constant independent of the radius. -/

namespace W57.ArcBuckets

private theorem norm_exp_sub_le (u v : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - Complex.exp ((v : ℂ) * Complex.I)‖ ≤
      |u - v| := by
  have hsplit : Complex.exp ((u : ℂ) * Complex.I) =
      Complex.exp ((v : ℂ) * Complex.I) * Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  calc
    _ = ‖Complex.exp ((v : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1)‖ := by
          rw [hsplit, mul_sub, mul_one]
    _ = ‖Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1‖ := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ ≤ |u - v| := by
          simpa only [Real.norm_eq_abs] using
            (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u - v))

/-- Chord length is bounded by arc length for the principal arguments. -/
theorem dist_le_radius_mul_arg_sub {x y : ℂ} {D : ℝ}
    (hx : ‖x‖ = D) (hy : ‖y‖ = D) :
    dist x y ≤ D * |x.arg - y.arg| := by
  have hD : 0 ≤ D := hx ▸ norm_nonneg x
  have hpx := Complex.norm_mul_exp_arg_mul_I x
  have hpy := Complex.norm_mul_exp_arg_mul_I y
  rw [hx] at hpx
  rw [hy] at hpy
  calc
    dist x y = ‖(D : ℂ) * (Complex.exp ((x.arg : ℂ) * Complex.I) -
        Complex.exp ((y.arg : ℂ) * Complex.I))‖ := by
          rw [dist_eq_norm, mul_sub, hpx, hpy]
    _ = D * ‖Complex.exp ((x.arg : ℂ) * Complex.I) -
        Complex.exp ((y.arg : ℂ) * Complex.I)‖ := by
          rw [norm_mul]
          simp [abs_of_nonneg hD]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_exp_sub_le x.arg y.arg) hD

/-- Three distinct points on this circle have all pairwise distances below 13.
The hypothesis uses the real cardinality directly, without rounding D. -/
theorem exists_close_triple (P : Finset ℂ) {D : ℝ} (hD : 2 ≤ D)
    (hcard : 2 * D ≤ (P.card : ℝ)) (hnorm : ∀ z ∈ P, ‖z‖ = D) :
    ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ dist x y < 13 ∧ dist x z < 13 ∧ dist y z < 13 := by
  classical
  let t : ℕ := ⌈D / 2⌉₊
  let coord (z : ℂ) : ℝ := (z.arg + Real.pi) * D / 13
  let bin (z : ℂ) : ℕ := ⌊coord z⌋₊
  have hDpos : 0 < D := by linarith
  have hcoord (z : ℂ) : 0 ≤ coord z := by
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg (by linarith [Complex.neg_pi_lt_arg z]) hDpos.le
  have hmap (z : ℂ) (_ : z ∈ P) : bin z ∈ Finset.range t := by
    apply Finset.mem_range.mpr
    apply (Nat.floor_lt (hcoord z)).mpr
    have hang : z.arg + Real.pi < (13 : ℝ) / 2 := by
      linarith [Complex.arg_le_pi z, Real.pi_lt_d2]
    have hmul := mul_lt_mul_of_pos_right hang hDpos
    have hceil : D / 2 ≤ (t : ℝ) := Nat.le_ceil (D / 2)
    dsimp [coord]
    nlinarith only [hmul, hceil]
  have ht : (t : ℝ) < D := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ D / 2 by linarith)
    change (⌈D / 2⌉₊ : ℝ) < D
    linarith
  have hc : (Finset.range t).card * 2 < P.card := by
    rw [Finset.card_range]
    have hr : (t : ℝ) * 2 < (P.card : ℝ) := by linarith
    exact_mod_cast hr
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := P) (t := Finset.range t) (f := bin) hmap hc
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp hi
  obtain ⟨hxP,hxi⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyP,hyi⟩ := Finset.mem_filter.mp hy
  obtain ⟨hzP,hzi⟩ := Finset.mem_filter.mp hz
  have close {a b : ℂ} (ha : a ∈ P) (hb : b ∈ P) (hab : bin a = bin b) :
      dist a b < 13 := by
    have lower (s : ℂ) : (bin s : ℝ) ≤ coord s := Nat.floor_le (hcoord s)
    have upper (s : ℂ) : coord s < (bin s : ℝ) + 1 := Nat.lt_floor_add_one (coord s)
    have hla := lower a
    have hua := upper a
    rw [hab] at hla hua
    have hlb := lower b
    have hub := upper b
    dsimp only [coord] at hla hua hlb hub
    have hdiff : |D * (a.arg - b.arg)| < 13 := by
      apply abs_lt.mpr
      constructor <;> nlinarith only [hla,hua,hlb,hub]
    rw [abs_mul, abs_of_nonneg hDpos.le] at hdiff
    exact (dist_le_radius_mul_arg_sub (hnorm a ha) (hnorm b hb)).trans_lt hdiff
  exact ⟨x,hxP,y,hyP,z,hzP,hxy,hxz,hyz,
    close hxP hyP (hxi.trans hyi.symm), close hxP hzP (hxi.trans hzi.symm),
    close hyP hzP (hyi.trans hzi.symm)⟩

#print axioms exists_close_triple

end W57.ArcBuckets



namespace W57.Circumcircle

private theorem det_lattice_vectors (s t : ℂ) (a b c d : ℤ) :
    det ((a : ℂ) * s + (b : ℂ) * t) ((c : ℂ) * s + (d : ℂ) * t) =
      ((a * d - b * c : ℤ) : ℝ) * det s t := by
  simp [det, Complex.mul_re, Complex.mul_im] <;> push_cast <;> ring

/-- Every oriented triangle determinant in a lattice coset is an integer multiple
of the determinant of its basis. This identity also allows a dependent basis. -/
theorem lattice_triangle_det_multiple {P : Set ℂ} {o s t z w v : ℂ}
    (hcoset : ∀ p ∈ P, ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hz : z ∈ P) (hw : w ∈ P) (hv : v ∈ P) :
    ∃ k : ℤ, det (w - z) (v - z) = (k : ℝ) * det s t := by
  obtain ⟨a, b, hzrep⟩ := hcoset z hz
  obtain ⟨c, d, hwrep⟩ := hcoset w hw
  obtain ⟨e, f, hvrep⟩ := hcoset v hv
  have hsub (i j m n : ℤ) :
      (o + (m : ℂ) * s + (n : ℂ) * t) - (o + (i : ℂ) * s + (j : ℂ) * t) =
        ((m - i : ℤ) : ℂ) * s + ((n - j : ℤ) : ℂ) * t := by
    push_cast
    ring
  refine ⟨(c - a) * (f - b) - (d - b) * (e - a), ?_⟩
  simp only [hzrep, hwrep, hvrep, hsub, det_lattice_vectors]

/-- The absolute determinant of a noncollinear triple in a lattice coset is
at least the absolute basis determinant. -/
theorem lattice_triangle_det_gap {P : Set ℂ} {o s t z w v : ℂ}
    (hcoset : ∀ p ∈ P, ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hz : z ∈ P) (hw : w ∈ P) (hv : v ∈ P)
    (hn : det (w - z) (v - z) ≠ 0) :
    |det s t| ≤ |det (w - z) (v - z)| := by
  obtain ⟨k, heq⟩ := lattice_triangle_det_multiple hcoset hz hw hv
  have hk : k ≠ 0 := by
    intro h
    apply hn
    simpa [h] using heq
  have hkpos : (0 : ℤ) < |k| := abs_pos.mpr hk
  have hki : (1 : ℤ) ≤ |k| := by omega
  have hkr : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hki
  calc
    |det s t| = 1 * |det s t| := (one_mul _).symm
    _ ≤ |(k : ℝ)| * |det s t| := mul_le_mul_of_nonneg_right hkr (abs_nonneg _)
    _ = _ := by rw [heq, abs_mul]

/-- A circle through three distinct sites of a lattice coset has radius at most
L³ divided by the absolute basis determinant if two successive chords are short. -/
theorem radius_le_of_short_lattice_chords {P : Set ℂ} {o s t z w v : ℂ} {L : ℝ}
    (hcoset : ∀ p ∈ P, ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hz : z ∈ P) (hw : w ∈ P) (hv : v ∈ P) (hbasis : det s t ≠ 0)
    (hwn : ‖w‖ = ‖z‖) (hvn : ‖v‖ = ‖z‖)
    (hzw : z ≠ w) (hwv : w ≠ v) (hvz : v ≠ z)
    (hshort₁ : dist z w ≤ L) (hshort₂ : dist w v ≤ L) :
    ‖z‖ ≤ L ^ 3 / |det s t| := by
  have hdet := abs_pos.mp (abs_det_pos hwn hvn hzw hwv hvz)
  exact radius_le_of_short_chords hwn hvn hshort₁ hshort₂
    (abs_pos.mpr hbasis) (lattice_triangle_det_gap hcoset hz hw hv hdet)

end W57.Circumcircle

#print axioms W57.Circumcircle.lattice_triangle_det_gap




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





namespace W57.CyclicSpacing

/-- The last-to-first step includes the missing turn at the argument cut. -/
noncomputable def gap {n : ℕ} (a : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  a (finRotate _ i) - a i + if i = Fin.last n then 2 * Real.pi else 0

theorem sum_gap {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∑ i, gap a i = 2 * Real.pi := by
  classical
  have hrotate : (∑ i : Fin (n + 1), a (finRotate (n + 1) i)) = ∑ i, a i :=
    Equiv.sum_comp (finRotate (n + 1)) a
  simp only [gap, Finset.sum_add_distrib, Finset.sum_sub_distrib, hrotate, sub_self, zero_add]
  simp

/-- One pair of cyclically consecutive angular gaps has at most the mean sum.
The algebraic estimate itself works for any sequence of real lifts. -/
theorem exists_double_gap {n : ℕ} (a : Fin (n + 1) → ℝ) :
    ∃ i, gap a i + gap a (finRotate _ i) ≤ 4 * Real.pi / (n + 1 : ℝ) := by
  classical
  have total : ∑ i, (gap a i + gap a (finRotate _ i)) = 4 * Real.pi := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp, sum_gap]
    ring
  have mean : (∑ _i : Fin (n + 1), 4 * Real.pi / (n + 1 : ℝ)) = 4 * Real.pi := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    have hn0 : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn0]
  by_contra! h
  have hlt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  rw [mean, total] at hlt
  exact (lt_irrefl _ hlt)

private theorem three_indices {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) :
    i ≠ finRotate _ i ∧ i ≠ finRotate _ (finRotate _ i) ∧
      finRotate _ i ≠ finRotate _ (finRotate _ i) := by
  have step (u : Fin (n + 1)) : (finRotate _ u).val =
      if u.val = n then 0 else u.val + 1 := by
    rw [coe_finRotate]
    by_cases he : u = Fin.last n
    · simp [he]
    · have hv : u.val ≠ n := fun h => he (Fin.ext h)
      simp [he, hv]
  have base (a b c : ℕ) (ha : a ≤ n)
      (hb : b = if a = n then 0 else a + 1)
      (hc : c = if b = n then 0 else b + 1) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    split_ifs at hb hc <;> omega
  obtain ⟨h₁,h₂,h₃⟩ := base _ _ _ (Nat.le_of_lt_succ i.isLt) (step i) (step (finRotate _ i))
  exact ⟨fun h => h₁ (congrArg Fin.val h), fun h => h₂ (congrArg Fin.val h),
    fun h => h₃ (congrArg Fin.val h)⟩

private theorem exp_chord (u b : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |u - b| := by
  have h : Complex.exp ((u : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * Complex.exp (Complex.I * ((u - b : ℝ) : ℂ)) := by
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  calc
    _ = ‖Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((u-b : ℝ) : ℂ)) - 1)‖ := by
      rw [h, mul_sub, mul_one]
    _ = ‖Complex.exp (Complex.I * ((u-b : ℝ) : ℂ)) - 1‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ ≤ _ := by simpa only [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := u-b))

private theorem dist_wrap {x y : ℂ} {D : ℝ} (hx : ‖x‖ = D) (hy : ‖y‖ = D) :
    dist x y ≤ D * (y.arg - x.arg + 2 * Real.pi) := by
  let b := y.arg + 2 * Real.pi
  have hper : Complex.exp ((b : ℂ) * Complex.I) = Complex.exp ((y.arg : ℂ) * Complex.I) := by
    dsimp [b]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hD : 0 ≤ D := hx ▸ norm_nonneg x
  have hpx := Complex.norm_mul_exp_arg_mul_I x
  have hpy := Complex.norm_mul_exp_arg_mul_I y
  rw [hx] at hpx
  rw [hy] at hpy
  have harg : x.arg ≤ b := by dsimp [b]; linarith [Complex.arg_le_pi x, Complex.neg_pi_lt_arg y]
  calc
    dist x y = ‖(D : ℂ) * (Complex.exp ((x.arg : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I))‖ := by
      rw [dist_eq_norm, mul_sub, hper, hpx, hpy]
    _ = D * ‖Complex.exp ((x.arg : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ := by
      rw [norm_mul]; simp [abs_of_nonneg hD]
    _ ≤ D * |x.arg - b| := mul_le_mul_of_nonneg_left (exp_chord x.arg b) hD
    _ = _ := by rw [abs_of_nonpos (sub_nonpos.mpr harg)]; dsimp [b]; ring

/-- The cyclically ordered circle points contain three distinct sites whose
two consecutive chords have the sharp mean-length bound. -/
theorem exists_short_chords (P : Finset ℂ) {D : ℝ} (hD : 0 ≤ D) (hsize : 3 ≤ P.card)
    (hnorm : ∀ z ∈ P, ‖z‖ = D) :
    ∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      (P.card : ℝ) * (dist x y + dist y z) ≤ 4 * Real.pi * D := by
  classical
  cases hm : P.card with
  | zero => omega
  | succ n =>
    let A := P.image Complex.arg
    have hA : A.card = n + 1 := by
      calc
        _ = P.card := Finset.card_image_of_injOn (by
          intro x hx y hy he
          exact Complex.ext_norm_arg ((hnorm x hx).trans (hnorm y hy).symm) he)
        _ = _ := hm
    let a := A.orderEmbOfFin hA
    have pre (i : Fin (n + 1)) : ∃ z ∈ P, z.arg = a i :=
      Finset.mem_image.mp (A.orderEmbOfFin_mem hA i)
    choose p hp harg using pre
    have hinj : Function.Injective p := by
      intro i j he
      apply a.injective
      rw [← harg i, ← harg j, he]
    have hstep (i : Fin (n + 1)) : dist (p i) (p (finRotate _ i)) ≤ D * gap a i := by
      by_cases h : i = Fin.last n
      · have hd := dist_wrap (hnorm _ (hp i)) (hnorm _ (hp (finRotate _ i)))
        simpa only [gap, if_pos h, harg] using hd
      · have ha : a i ≤ a (finRotate _ i) := a.monotone ((lt_finRotate_iff_ne_last i).mpr h).le
        have hd := ArcBuckets.dist_le_radius_mul_arg_sub (hnorm _ (hp (finRotate _ i))) (hnorm _ (hp i))
        rw [harg, harg, abs_of_nonneg (sub_nonneg.mpr ha), dist_comm] at hd
        simpa only [gap, if_neg h, add_zero] using hd
    obtain ⟨i,hi⟩ := exists_double_gap a
    have hj := hstep i
    have hk := hstep (finRotate _ i)
    have hshort : dist (p i) (p (finRotate _ i)) + dist (p (finRotate _ i)) (p (finRotate _ (finRotate _ i)))
        ≤ D * (4 * Real.pi / (n + 1 : ℝ)) := by
      calc
        _ ≤ D * gap a i + D * gap a (finRotate _ i) := add_le_add hj hk
        _ = _ := (mul_add _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hi hD
    obtain ⟨h₁,h₂,h₃⟩ := three_indices (show 2 ≤ n by omega) i
    refine ⟨_,hp i,_,hp (finRotate _ i),_,hp (finRotate _ (finRotate _ i)),
      fun h => h₁ (hinj h), fun h => h₂ (hinj h), fun h => h₃ (hinj h), ?_⟩
    rw [← mul_div_assoc] at hshort
    have hmpos : (0 : ℝ) < n + 1 := by positivity
    have h := (le_div_iff₀ hmpos).1 hshort
    push_cast
    nlinarith only [h]

end W57.CyclicSpacing

#print axioms W57.CyclicSpacing.exists_short_chords



namespace W57.CyclicSpacing

/-- Given at least two orientations per unordered chord and D ≤ k, the circle
bounds the product of the integer count k and any determinant gap by π³. -/
theorem count_mul_gap_le (P : Finset ℂ) (k : ℕ) {D δ : ℝ} (hD : 0 < D)
    (hDk : D ≤ (k : ℝ)) (hcard : 2 * k ≤ P.card) (hsize : 3 ≤ P.card)
    (hnorm : ∀ z ∈ P, ‖z‖ = D)
    (hgap : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
      δ ≤ |Circumcircle.det (y - x) (z - x)|) :
    δ * (k : ℝ) ≤ Real.pi ^ 3 := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,hlen⟩ := exists_short_chords P hD.le hsize hnorm
  let S := dist x y + dist y z
  have hS : 0 ≤ S := add_nonneg dist_nonneg dist_nonneg
  have hk : (0 : ℝ) < k := hD.trans_le hDk
  have hcard' : 2 * (k : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hcard
  change (P.card : ℝ) * S ≤ _ at hlen
  have hks : (k : ℝ) * S ≤ 2 * Real.pi * D := by
    have hb := mul_le_mul_of_nonneg_right hcard' hS
    nlinarith only [hb, hlen]
  have hSbound : S ≤ 2 * Real.pi := by
    by_contra! h
    have hstrict := mul_lt_mul_of_pos_left h hk
    have hle := mul_le_mul_of_nonneg_left hDk (show 0 ≤ 2 * Real.pi by positivity)
    nlinarith only [hstrict, hks, hle]
  have hs2 := mul_le_mul hSbound hSbound hS (show 0 ≤ 2 * Real.pi by positivity)
  have hs3 : S ^ 3 / 4 ≤ Real.pi ^ 2 * S := by
    have hb := mul_le_mul_of_nonneg_right hs2 hS
    nlinarith only [hb]
  have hp := SharpBuckets.chord_product_le_of_sum (x := x) (y := y) (z := z)
    (show dist x y + dist y z ≤ S from le_rfl)
  have hid := Circumcircle.chord_product ((hnorm y hy).trans (hnorm x hx).symm)
    ((hnorm z hz).trans (hnorm x hx).symm)
  rw [hnorm x hx] at hid
  have ha := mul_le_mul_of_nonneg_left (hgap x hx y hy z hz hxy hxz hyz)
    (show 0 ≤ 2 * D by positivity)
  rw [hid] at ha
  have hkarea := mul_le_mul_of_nonneg_right ((ha.trans hp).trans hs3) hk.le
  have hkarc := mul_le_mul_of_nonneg_left hks (sq_nonneg Real.pi)
  by_contra! h
  have hstrict := mul_lt_mul_of_pos_left h (show 0 < 2 * D by positivity)
  nlinarith only [hstrict, hkarea, hkarc]

/-- The integer chord count rounds the strict estimate k < 36 down to 35. -/
theorem lattice_radius_le_35 (P : Finset ℂ) (k : ℕ) {D : ℝ} {o s t : ℂ}
    (hDk : D ≤ (k : ℝ)) (hcard : 2 * k ≤ P.card)
    (hnorm : ∀ z ∈ P, ‖z‖ = D)
    (hcoset : ∀ p ∈ (P : Set ℂ), ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hcov : Real.sqrt 3 / 2 ≤ |Circumcircle.det s t|) : D ≤ 35 := by
  by_contra! hD
  have hk35 : (35 : ℝ) < k := hD.trans_le hDk
  have hk35n : 35 < k := by exact_mod_cast hk35
  have hk36 : (36 : ℝ) ≤ k := by exact_mod_cast (show 36 ≤ k by omega)
  have hsize : 3 ≤ P.card := by omega
  have hbound := count_mul_gap_le P k (show 0 < D by linarith) hDk hcard hsize hnorm (by
    intro x hx y hy z hz hxy hxz hyz
    have hn := Circumcircle.abs_det_pos ((hnorm y hy).trans (hnorm x hx).symm)
      ((hnorm z hz).trans (hnorm x hx).symm) hxy hyz hxz.symm
    exact Circumcircle.lattice_triangle_det_gap hcoset hx hy hz (abs_pos.mp hn))
  have hroot : (173 : ℝ) / 100 ≤ Real.sqrt 3 := by
    by_contra! h
    have hsq := mul_le_mul h.le h.le (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 173 / 100)
    nlinarith only [hsq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hpi : Real.pi ^ 3 ≤ (3.1416 : ℝ) ^ 3 :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le _
  have hlow := mul_le_mul (show (173 : ℝ) / 200 ≤ |Circumcircle.det s t| by linarith)
    hk36 (by norm_num : (0 : ℝ) ≤ 36) (abs_nonneg _)
  nlinarith only [hlow, hbound, hpi]

end W57.CyclicSpacing

#print axioms W57.CyclicSpacing.lattice_radius_le_35



namespace W57.TubeProjection

open ComplexConjugate

private theorem norm_coords (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The real coordinate of a starting point lies in an interval of length 3Dη,
provided the prescribed displacement has already been rotated to the positive real axis. -/
theorem strip {z : ℂ} {m D η : ℝ} (hD : 1 ≤ D) (hm : 3/4 ≤ m) (hm' : m ≤ D/4)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (hz : ‖z‖ = D)
    (hdefect : |‖z + (m : ℂ)‖ - D| ≤ η) :
    |z.re + m/2| ≤ (3/2)*D*η ∧ |z.re| ≤ D/2 := by
  have h₁ := norm_coords (z + (m : ℂ))
  have h₂ := norm_coords z
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero] at h₁
  rw [hz] at h₂
  have hdiff : (‖z + (m : ℂ)‖ - D) * (‖z + (m : ℂ)‖ + D) = 2*m*(z.re+m/2) := by
    nlinarith only [h₁,h₂]
  have hp := (abs_le.mp hdefect).2
  have hb : ‖z + (m : ℂ)‖ + D ≤ 2*D+η := by linarith
  have hnn : 0 ≤ ‖z + (m : ℂ)‖ + D := by linarith [norm_nonneg (z+(m:ℂ))]
  have hstrip : 2*m*|z.re+m/2| ≤ η*(2*D+η) := by
    have hmul := mul_le_mul hdefect hb hnn hη
    calc
      _ = |2*m*(z.re+m/2)| := by rw [abs_mul, abs_of_nonneg (show 0 ≤ 2*m by linarith)]
      _ = |‖z+(m:ℂ)‖-D| * (‖z+(m:ℂ)‖+D) := by rw [← hdiff, abs_mul, abs_of_nonneg hnn]
      _ ≤ _ := hmul
  have hlo := mul_le_mul_of_nonneg_right (show (3/2:ℝ) ≤ 2*m by linarith) (abs_nonneg (z.re+m/2))
  have hhi := mul_le_mul_of_nonneg_left (show 2*D+η ≤ (9/4)*D by linarith) hη
  have hcenter : |z.re + m/2| ≤ (3/2)*D*η := by nlinarith only [hlo,hstrip,hhi]
  have hwidth := mul_le_mul_of_nonneg_left hη' (show 0 ≤ (3/2)*D by linarith)
  obtain ⟨ha,hb'⟩ := abs_le.mp hcenter
  exact ⟨hcenter, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem im_lower {z : ℂ} {D : ℝ} (hD : 0 ≤ D) (hz : ‖z‖ = D) (hx : |z.re| ≤ D/2) :
    D/2 ≤ |z.im| := by
  have hs := norm_coords z
  rw [hz] at hs
  have hr := (sq_le_sq₀ (abs_nonneg z.re) (by positivity : 0 ≤ D/2)).2 hx
  rw [sq_abs] at hr
  by_contra! h
  have hi := (sq_lt_sq₀ (abs_nonneg z.im) (by positivity : 0 ≤ D/2)).2 h
  rw [sq_abs] at hi
  nlinarith only [hs,hr,hi,sq_nonneg D]

/-- On either half of a circle, away from the real-axis extrema, real
projection controls the full distance with an absolute Lipschitz constant. -/
theorem dist_le_two_projection {z w : ℂ} {D : ℝ} (hD : 0 < D)
    (hz : ‖z‖ = D) (hw : ‖w‖ = D) (hzu : |z.re| ≤ D/2) (hwu : |w.re| ≤ D/2)
    (hside : (0 ≤ z.im ∧ 0 ≤ w.im) ∨ (z.im ≤ 0 ∧ w.im ≤ 0)) :
    dist z w ≤ 2*|z.re-w.re| := by
  have hsv := im_lower hD.le hz hzu
  have htv := im_lower hD.le hw hwu
  have hsumv : D ≤ |z.im + w.im| := by
    rcases hside with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [abs_of_nonneg ha] at hsv
      rw [abs_of_nonneg hb] at htv
      rw [abs_of_nonneg (add_nonneg ha hb)]
      linarith
    · rw [abs_of_nonpos ha] at hsv
      rw [abs_of_nonpos hb] at htv
      rw [abs_of_nonpos (add_nonpos ha hb)]
      linarith
  have hsumu : |z.re+w.re| ≤ D := (abs_add_le _ _).trans (by linarith)
  have h₁ := norm_coords z
  have h₂ := norm_coords w
  rw [hz] at h₁
  rw [hw] at h₂
  have he : (z.im-w.im)*(z.im+w.im) = -((z.re-w.re)*(z.re+w.re)) := by
    nlinarith only [h₁,h₂]
  have he' : |z.im-w.im| * |z.im+w.im| = |z.re-w.re| * |z.re+w.re| := by
    rw [← abs_mul, ← abs_mul, he, abs_neg]
  have him : |z.im-w.im| ≤ |z.re-w.re| := by
    by_contra! h
    have hstrict := mul_lt_mul_of_pos_right h hD
    have hlo := mul_le_mul_of_nonneg_left hsumv (abs_nonneg (z.im-w.im))
    have hhi := mul_le_mul_of_nonneg_left hsumu (abs_nonneg (z.re-w.re))
    linarith only [hstrict, hlo, hhi, he']
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 2*|z.re-w.re|)).mp
  have hisq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 him
  rw [sq_abs, sq_abs] at hisq
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity), mul_pow, sq_abs]
  nlinarith only [hisq, sq_nonneg (z.re-w.re)]

/-- Rotation taking t to the positive real length of t. -/
noncomputable def turn (t z : ℂ) : ℂ := z * (conj t / (‖t‖ : ℂ))

theorem norm_turn {t : ℂ} (ht : t ≠ 0) (z : ℂ) : ‖turn t z‖ = ‖z‖ := by
  simp only [turn, norm_mul, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg t), div_self (norm_ne_zero_iff.mpr ht), mul_one]

theorem turn_self {t : ℂ} (ht : t ≠ 0) : turn t t = (‖t‖ : ℂ) := by
  have hn : (‖t‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr ht)
  rw [turn, ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  field_simp

theorem dist_turn {t : ℂ} (ht : t ≠ 0) (x y : ℂ) : dist (turn t x) (turn t y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, show turn t x - turn t y = turn t (x-y) by
    simp only [turn, sub_mul], norm_turn ht]

/-- Approximate circle chords with a nonzero step of length at least one
give the strip bounds in normalized coordinates. -/
theorem strip_of_step {t x y : ℂ} {D L η : ℝ} (hD : 4*(L+1) ≤ D)
    (hη : 0 ≤ η) (hη' : η ≤ 1/4) (hx : ‖x‖ = D) (hy : ‖y‖ = D)
    (hlo : 1 ≤ ‖y-x‖) (hhi : ‖y-x‖ ≤ L) (herr : ‖(y-x)-t‖ ≤ η) :
    t ≠ 0 ∧ |(turn t x).re + ‖t‖/2| ≤ (3/2)*D*η ∧ |(turn t x).re| ≤ D/2 := by
  have hmt : |‖y-x‖-‖t‖| ≤ η := (abs_norm_sub_norm_le (y-x) t).trans herr
  obtain ⟨ha,hb⟩ := abs_le.mp hmt
  have hm : (3/4 : ℝ) ≤ ‖t‖ := by linarith
  have hm' : ‖t‖ ≤ D/4 := by linarith
  have ht : t ≠ 0 := norm_pos_iff.mp (by linarith : 0 < ‖t‖)
  have hn : ‖turn t x‖ = D := (norm_turn ht x).trans hx
  have hdefect : |‖turn t x + (‖t‖ : ℂ)‖ - D| ≤ η := by
    rw [← turn_self ht, show turn t x + turn t t = turn t (x+t) by simp only [turn, add_mul],
      norm_turn ht, ← hy]
    apply (abs_norm_sub_norm_le (x+t) y).trans
    rw [show x+t-y = -((y-x)-t) by abel, norm_neg]
    exact herr
  exact ⟨ht, strip (by linarith) hm hm' hη hη' hn hdefect⟩

end W57.TubeProjection

#print axioms W57.TubeProjection.strip_of_step



namespace W57.TubeProjection

/-- An interval of width W on each of two sides contains at most 4W+2
points if two points on the same side have projections at least 1/2 apart. -/
theorem card_le_of_projection {α : Type*} (S : Finset α) (u : α → ℝ) (side : α → Bool)
    {A W : ℝ} (hW : 0 ≤ W) (hl : ∀ x ∈ S, A ≤ u x) (hr : ∀ x ∈ S, u x ≤ A+W)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → side x = side y → 1 ≤ 2*|u x-u y|) :
    (S.card : ℝ) ≤ 4*W+2 := by
  classical
  let bin (x : α) := ⌊2*(u x-A)⌋₊
  let code (x : α) := (side x,bin x)
  let T := (Finset.univ : Finset Bool) ×ˢ Finset.range (⌊2*W⌋₊+1)
  have hpos (x) (hx : x ∈ S) : 0 ≤ 2*(u x-A) := by linarith [hl x hx]
  have hlow (x) (hx : x ∈ S) : (bin x : ℝ) ≤ 2*(u x-A) := Nat.floor_le (hpos x hx)
  have hhigh (x) : 2*(u x-A) < (bin x : ℝ)+1 := Nat.lt_floor_add_one _
  have hinj : Set.InjOn code (S : Set α) := by
    intro x hx y hy he
    have hside : side x = side y := congrArg Prod.fst he
    have hbin : bin x = bin y := congrArg Prod.snd he
    by_contra hne
    have hfar := hsep x hx y hy hne hside
    have ha := hlow x hx
    have hb := hhigh x
    rw [hbin] at ha hb
    have hc := hlow y hy
    have hd := hhigh y
    have hnear : |u x-u y| < 1/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsub : S.image code ⊆ T := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _,Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)⟩
    exact Nat.floor_le_floor (show 2*(u x-A) ≤ 2*W by linarith [hr x hx])
  have hn : S.card ≤ 2*(⌊2*W⌋₊+1) := by
    calc
      _ = (S.image code).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ T.card := Finset.card_le_card hsub
      _ = _ := by simp [T]
  have hn' : (S.card : ℝ) ≤ 2*((⌊2*W⌋₊ : ℝ)+1) := by exact_mod_cast hn
  have hw := Nat.floor_le (show 0 ≤ 2*W by positivity)
  linarith

/-- Uniform count of the starting sites of approximate realizations of t.
Each starting site may use its own endpoint anywhere on the circle. -/
theorem approximate_starts_card (S : Finset ℂ) (t : ℂ) {D L η : ℝ}
    (hL : 0 ≤ L) (hD : 4*(L+1) ≤ D) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (hnorm : ∀ x ∈ S, ‖x‖ = D)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y)
    (hstep : ∀ x ∈ S, ∃ y : ℂ, ‖y‖ = D ∧ 1 ≤ ‖y-x‖ ∧ ‖y-x‖ ≤ L ∧ ‖(y-x)-t‖ ≤ η) :
    (S.card : ℝ) ≤ 12*D*η+2 := by
  classical
  let u (x : ℂ) := (turn t x).re
  let side (x : ℂ) := decide (0 ≤ (turn t x).im)
  let A := -‖t‖/2 - (3/2)*D*η
  let W := 3*D*η
  have hp : 0 < D := by linarith
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hs (x) (hx : x ∈ S) : t ≠ 0 ∧ |u x + ‖t‖/2| ≤ (3/2)*D*η ∧ |u x| ≤ D/2 := by
    obtain ⟨y, hy, hlo, hhi, he⟩ := hstep x hx
    exact strip_of_step hD hη hη' (hnorm x hx) hy hlo hhi he
  have hl (x) (hx : x ∈ S) : A ≤ u x := by
    have h := (abs_le.mp (hs x hx).2.1).1
    dsimp only [A]
    linarith
  have hr (x) (hx : x ∈ S) : u x ≤ A+W := by
    have h := (abs_le.mp (hs x hx).2.1).2
    dsimp only [A, W]
    linarith
  have hsides (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hne : x ≠ y) (he : side x = side y) :
      1 ≤ 2*|u x-u y| := by
    obtain ⟨ht,_,hxu⟩ := hs x hx
    have hyu := (hs y hy).2.2
    have hsign : (0 ≤ (turn t x).im ∧ 0 ≤ (turn t y).im) ∨
        ((turn t x).im ≤ 0 ∧ (turn t y).im ≤ 0) := by
      by_cases h₁ : 0 ≤ (turn t x).im
      · left
        refine ⟨h₁, ?_⟩
        by_contra h₂
        simp [side, h₁, h₂] at he
      · right
        refine ⟨(lt_of_not_ge h₁).le, ?_⟩
        by_contra! h₂
        simp [side, h₁, h₂.le] at he
    have hmetric := dist_le_two_projection hp ((norm_turn ht x).trans (hnorm x hx))
      ((norm_turn ht y).trans (hnorm y hy)) hxu hyu hsign
    rw [dist_turn ht] at hmetric
    exact (hsep x hx y hy hne).trans hmetric
  have hcnt := card_le_of_projection S u side hW hl hr hsides
  dsimp only [W] at hcnt
  linarith only [hcnt]

end W57.TubeProjection

#print axioms W57.TubeProjection.approximate_starts_card



namespace W57.TubeProjection

/-- Ordered nontrivial chords realized within η of t, of length at most L. -/
noncomputable def pairs (S : Finset ℂ) (t : ℂ) (L η : ℝ) : Finset (ℂ × ℂ) :=
  (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ ‖p.2-p.1‖ ≤ L ∧ ‖(p.2-p.1)-t‖ ≤ η)

/-- Unit separation of the endpoints makes the starting-point map injective
when the displacement tolerance is at most 1/4. -/
theorem pairs_card_le (S : Finset ℂ) (t : ℂ) {D L η : ℝ}
    (hL : 0 ≤ L) (hD : 4*(L+1) ≤ D) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (hnorm : ∀ x ∈ S, ‖x‖ = D) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) :
    ((pairs S t L η).card : ℝ) ≤ 12*D*η+2 := by
  classical
  let P := pairs S t L η
  let X := P.image Prod.fst
  have hsub : X ⊆ S := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hinj : Set.InjOn Prod.fst (P : Set (ℂ × ℂ)) := by
    intro p hp q hq hstart
    obtain ⟨hpS,_,_,hpe⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqS,_,_,hqe⟩ := Finset.mem_filter.mp hq
    change p.1 = q.1 at hstart
    apply Prod.ext hstart
    by_contra hne
    have hfar := hsep _ (Finset.mem_product.mp hpS).2 _ (Finset.mem_product.mp hqS).2 hne
    have he : p.2-q.2 = ((p.2-p.1)-t)-((q.2-q.1)-t) := by rw [hstart]; abel
    rw [dist_eq_norm, he] at hfar
    have hnear := norm_sub_le ((p.2-p.1)-t) ((q.2-q.1)-t)
    linarith
  have hcard : X.card = P.card := Finset.card_image_of_injOn hinj
  change (P.card : ℝ) ≤ _
  rw [← hcard]
  apply approximate_starts_card X t hL hD hη hη'
    (fun x hx => hnorm _ (hsub hx)) (fun x hx y hy => hsep _ (hsub hx) _ (hsub hy))
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hpS,hne,hlen,herr⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hpS
  refine ⟨p.2, hnorm _ hb, ?_, hlen, herr⟩
  simpa only [dist_eq_norm] using hsep _ hb _ ha hne.symm

/-- Approximate realizations of all prescribed nonzero or zero steps on a circle. -/
theorem finite_steps_card_le (S H : Finset ℂ) {D L η : ℝ}
    (hL : 0 ≤ L) (hD : 4*(L+1) ≤ D) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (hnorm : ∀ x ∈ S, ‖x‖ = D) (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist x y) :
    ((H.biUnion (fun t => pairs S t L η)).card : ℝ) ≤ (H.card : ℝ)*(12*D*η+2) := by
  classical
  have hc : (H.biUnion (fun t => pairs S t L η)).card ≤
      ∑ t ∈ H, (pairs S t L η).card := Finset.card_biUnion_le
  calc
    _ ≤ ∑ t ∈ H, ((pairs S t L η).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _t ∈ H, (12*D*η+2) :=
      Finset.sum_le_sum fun t _ => pairs_card_le S t hL hD hη hη' hnorm hsep
    _ = _ := by simp [nsmul_eq_mul] <;> ring

end W57.TubeProjection

#print axioms W57.TubeProjection.finite_steps_card_le




/-! The number of short displacements actually used by a finite site set in
one translate of a separated additive subgroup. Each grain may have its own
subgroup and translate. Only finite sets of realized displacements are counted. -/

open Set Metric MeasureTheory EuclideanGeometry
open scoped BigOperators Classical

namespace W57.LocalDifferences

variable {E : Type*} [NormedAddCommGroup E]

/-- Distinct displacement vectors of length at most L between sites of X. -/
noncomputable def shortDifferences (X : Finset E) (L : ℝ) : Finset E := by
  classical
  exact ((X.product X).image (fun pq => pq.1 - pq.2)).filter (fun z => ‖z‖ ≤ L)

theorem mem_shortDifferences {X : Finset E} {L : ℝ} {z : E} :
    z ∈ shortDifferences X L ↔ (∃ p ∈ X, ∃ q ∈ X, p - q = z) ∧ ‖z‖ ≤ L := by
  classical
  constructor
  · intro hz
    obtain ⟨him,hn⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨p,q⟩,hpq,he⟩ := Finset.mem_image.mp him
    exact ⟨⟨p,(Finset.mem_product.mp hpq).1,q,(Finset.mem_product.mp hpq).2,he⟩,hn⟩
  · rintro ⟨⟨p,hp,q,hq,he⟩,hn⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,he⟩,hn⟩

/-- All realized differences of a coset belong to the subgroup. -/
theorem shortDifferences_mem_subgroup {X : Finset E} {L : ℝ} (G : AddSubgroup E) (o : E)
    (hX : ∀ p ∈ X, p - o ∈ G) {z : E} (hz : z ∈ shortDifferences X L) : z ∈ G := by
  obtain ⟨p,hp,q,hq,rfl⟩ := (mem_shortDifferences.mp hz).1
  simpa only [sub_sub_sub_cancel_right] using G.sub_mem (hX p hp) (hX q hq)

/-- Unit separation of the subgroup gives separation of the realized
increments, including increments that came from four different sites. -/
theorem separated_shortDifferences {X : Finset E} {L : ℝ} (G : AddSubgroup E) (o : E)
    (hX : ∀ p ∈ X, p - o ∈ G) (hG : ∀ z ∈ G, z ≠ 0 → 1 ≤ ‖z‖)
    {v w : E} (hv : v ∈ shortDifferences X L) (hw : w ∈ shortDifferences X L) (hne : v ≠ w) :
    1 ≤ dist v w := by
  rw [dist_eq_norm]
  exact hG (v-w) (G.sub_mem (shortDifferences_mem_subgroup G o hX hv)
    (shortDifferences_mem_subgroup G o hX hw)) (sub_ne_zero.mpr hne)

private theorem disk_area (p : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball p r) = ENNReal.ofReal (r^2 * Real.pi) := by
  rw [Complex.volume_ball,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hr,
    ← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]

/-- The area of disjoint half-unit disks gives an explicit integer-scale
bound for complex increments, directly in the plane of diameter vectors. -/
theorem complex_card_le (S : Finset ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ dist p q) (hball : ∀ p ∈ S, ‖p‖ ≤ L) :
    (S.card : ℝ) ≤ (2 * L + 1)^2 := by
  classical
  have hdis : (S : Set ℂ).PairwiseDisjoint (fun p => Metric.ball p (1/2)) := by
    intro p hp q hq hpq
    apply Metric.ball_disjoint_ball
    linarith only [hsep p hp q hq hpq]
  have hincl : (⋃ p ∈ S, Metric.ball p (1/2)) ⊆ Metric.ball (0 : ℂ) (L+1/2) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨p,hp,hxp⟩ := hx
    have ht := dist_triangle x p 0
    rw [dist_zero_right p] at ht
    exact Metric.mem_ball.mpr (by linarith only [ht,Metric.mem_ball.mp hxp,hball p hp])
  have hm := measure_mono (μ := volume) hincl
  rw [MeasureTheory.measure_biUnion_finset hdis (fun _ _ => measurableSet_ball),
    disk_area (0 : ℂ) (show 0 ≤ L+1/2 by linarith)] at hm
  simp only [disk_area _ (show (0 : ℝ) ≤ 1/2 by norm_num),Finset.sum_const,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hm
  have hre := (ENNReal.ofReal_le_ofReal_iff
    (show 0 ≤ (L+1/2)^2 * Real.pi by positivity)).mp hm
  have hscaled : (S.card : ℝ) * Real.pi ≤ (2*L+1)^2 * Real.pi := by
    nlinarith only [hre]
  exact (mul_le_mul_iff_of_pos_right Real.pi_pos).mp hscaled

/-- Explicit per-grain bound with a freely chosen subgroup and translate. -/
theorem shortDifferences_card {X : Finset ℂ} {L : ℝ} (hL : 0 ≤ L)
    (G : AddSubgroup ℂ) (o : ℂ) (hX : ∀ p ∈ X, p-o ∈ G)
    (hG : ∀ z ∈ G, z ≠ 0 → 1 ≤ ‖z‖) :
    ((shortDifferences X L).card : ℝ) ≤ (2*L+1)^2 :=
  complex_card_le _ hL (fun _ hp _ hq hne => separated_shortDifferences G o hX hG hp hq hne)
    (fun _ hp => (mem_shortDifferences.mp hp).2)

/-- Subgroups of different grains need no common lattice, basis, or
covolume. Increments that occur in multiple grains are counted just once. -/
theorem biUnion_shortDifferences_card {ι : Type*} (I : Finset ι)
    (X : ι → Finset ℂ) (G : ι → AddSubgroup ℂ) (o : ι → ℂ) {L : ℝ} (hL : 0 ≤ L)
    (hX : ∀ i ∈ I, ∀ p ∈ X i, p-o i ∈ G i)
    (hG : ∀ i ∈ I, ∀ z ∈ G i, z ≠ 0 → 1 ≤ ‖z‖) :
    ((I.biUnion (fun i => shortDifferences (X i) L)).card : ℝ) ≤ (I.card : ℝ) * (2*L+1)^2 := by
  classical
  have hc : (I.biUnion (fun i => shortDifferences (X i) L)).card ≤
      ∑ i ∈ I, (shortDifferences (X i) L).card := Finset.card_biUnion_le
  calc
    _ ≤ ∑ i ∈ I, ((shortDifferences (X i) L).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _i ∈ I, (2*L+1)^2 := Finset.sum_le_sum fun i hi =>
      shortDifferences_card hL (G i) (o i) (hX i hi) (hG i hi)
    _ = _ := by simp [nsmul_eq_mul]


#print axioms biUnion_shortDifferences_card

end W57.LocalDifferences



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




namespace W57.ColoredArcs

/-- With bounded errors, the near realizations of a displacement occupy two
short projection intervals. Delete their starts, then use the colored arc bound. -/
theorem card_le_of_approx_alphabet {m : ℕ} (hm : 0 < m) (Q H : Finset ℂ) {D η : ℝ}
    (hD : 4*(13*(m : ℝ)+1) ≤ D) (hη : 0 ≤ η) (hη' : η ≤ 1/4)
    (hn : ∀ x ∈ Q, ‖x‖ = D)
    (hs : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 1 ≤ dist x y) (color : ℂ → Fin m)
    (hsteps : ∀ x ∈ Q, ∀ y ∈ Q, color x = color y → dist x y < 13 * (m : ℝ) →
      ∃ t ∈ H, ‖(y-x)-t‖ ≤ η) :
    (Q.card : ℝ) ≤ D + (H.card : ℝ)*(12*D*η+2) := by
  classical
  let L := 13*(m : ℝ)
  let U := H.biUnion (fun t => W57.TubeProjection.pairs Q t L η)
  let B := U.image Prod.fst
  have hu : (U.card : ℝ) ≤ (H.card : ℝ)*(12*D*η+2) :=
    W57.TubeProjection.finite_steps_card_le Q H (show 0 ≤ L by dsimp [L]; positivity) hD hη hη' hn hs
  have hbn : B.card ≤ U.card := Finset.card_image_le
  have hb : (B.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hbn
  have hgood : ((Q \ B).card : ℝ) ≤ D := by
    by_contra! h
    obtain ⟨x,hx,y,hy,hxy,he,hclose⟩ := exists_close_pair hm (Q \ B)
      (by linarith [show 0 ≤ (m : ℝ) by positivity]) h
      (fun _ hz => hn _ (Finset.mem_sdiff.mp hz).1) color
    have hxQ := (Finset.mem_sdiff.mp hx).1
    have hyQ := (Finset.mem_sdiff.mp hy).1
    obtain ⟨t,ht,herr⟩ := hsteps x hxQ y hyQ he hclose
    have hlen : ‖y-x‖ ≤ L := by simpa only [← dist_eq_norm,dist_comm y x] using hclose.le
    have hp : (x,y) ∈ U := Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hxQ,hyQ⟩,hxy,hlen,herr⟩⟩
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image_of_mem Prod.fst hp)
  have hcard : Q.card ≤ (Q \ B).card + B.card := Finset.card_le_card_sdiff_add_card
  have hreal : (Q.card : ℝ) ≤ ((Q \ B).card : ℝ)+(B.card : ℝ) := by exact_mod_cast hcard
  linarith only [hreal,hgood,hb,hu]

end W57.ColoredArcs
#print axioms W57.ColoredArcs.card_le_of_approx_alphabet

#eval Lean.versionString
