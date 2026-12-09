import Mathlib
namespace Erdos99
def HasMinDist1 (A : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q ≥ 1) ∧
  (∃ p ∈ A, ∃ q ∈ A, dist p q = 1)
end Erdos99



/- A finite translated triangular-lattice disk certified by the extreme sites
of 116 horizontal rows. Distances and cardinalities are measured on the
actual image of these rows. -/
namespace W57.Disk9078

set_option maxRecDepth 4096

structure Row where
  j : ℤ
  first : ℤ
  count : ℕ
deriving DecidableEq

def firstRow : Row := ⟨-57, 25, 9⟩

def rows : List Row := firstRow :: [
  ⟨-56, 19, 21⟩, ⟨-55, 15, 28⟩, ⟨-54, 12, 33⟩, ⟨-53, 9, 38⟩, ⟨-52, 6, 42⟩,
  ⟨-51, 4, 45⟩, ⟨-50, 2, 48⟩, ⟨-49, 0, 51⟩, ⟨-48, -2, 54⟩, ⟨-47, -4, 57⟩,
  ⟨-46, -5, 59⟩, ⟨-45, -7, 62⟩, ⟨-44, -9, 64⟩, ⟨-43, -10, 66⟩, ⟨-42, -12, 68⟩,
  ⟨-41, -13, 70⟩, ⟨-40, -14, 71⟩, ⟨-39, -16, 73⟩, ⟨-38, -17, 75⟩, ⟨-37, -18, 76⟩,
  ⟨-36, -19, 77⟩, ⟨-35, -21, 79⟩, ⟨-34, -22, 80⟩, ⟨-33, -23, 81⟩, ⟨-32, -24, 83⟩,
  ⟨-31, -25, 84⟩, ⟨-30, -26, 85⟩, ⟨-29, -27, 86⟩, ⟨-28, -28, 87⟩, ⟨-27, -29, 88⟩,
  ⟨-26, -30, 89⟩, ⟨-25, -31, 90⟩, ⟨-24, -32, 91⟩, ⟨-23, -33, 91⟩, ⟨-22, -34, 92⟩,
  ⟨-21, -35, 93⟩, ⟨-20, -35, 93⟩, ⟨-19, -36, 94⟩, ⟨-18, -37, 95⟩, ⟨-17, -38, 95⟩,
  ⟨-16, -39, 96⟩, ⟨-15, -39, 96⟩, ⟨-14, -40, 97⟩, ⟨-13, -41, 97⟩, ⟨-12, -42, 98⟩,
  ⟨-11, -42, 98⟩, ⟨-10, -43, 98⟩, ⟨-9, -44, 99⟩, ⟨-8, -44, 99⟩, ⟨-7, -45, 99⟩,
  ⟨-6, -45, 99⟩, ⟨-5, -46, 100⟩, ⟨-4, -47, 100⟩, ⟨-3, -47, 100⟩, ⟨-2, -48, 100⟩,
  ⟨-1, -48, 100⟩, ⟨0, -49, 100⟩, ⟨1, -49, 100⟩, ⟨2, -50, 100⟩, ⟨3, -50, 100⟩,
  ⟨4, -51, 100⟩, ⟨5, -51, 100⟩, ⟨6, -52, 100⟩, ⟨7, -52, 99⟩, ⟨8, -52, 99⟩,
  ⟨9, -53, 99⟩, ⟨10, -53, 99⟩, ⟨11, -53, 98⟩, ⟨12, -54, 98⟩, ⟨13, -54, 98⟩,
  ⟨14, -54, 97⟩, ⟨15, -55, 97⟩, ⟨16, -55, 96⟩, ⟨17, -55, 96⟩, ⟨18, -55, 95⟩,
  ⟨19, -56, 95⟩, ⟨20, -56, 94⟩, ⟨21, -56, 93⟩, ⟨22, -56, 93⟩, ⟨23, -56, 92⟩,
  ⟨24, -56, 91⟩, ⟨25, -57, 91⟩, ⟨26, -57, 90⟩, ⟨27, -57, 89⟩, ⟨28, -57, 88⟩,
  ⟨29, -57, 87⟩, ⟨30, -57, 86⟩, ⟨31, -57, 85⟩, ⟨32, -57, 84⟩, ⟨33, -57, 83⟩,
  ⟨34, -56, 81⟩, ⟨35, -56, 80⟩, ⟨36, -56, 79⟩, ⟨37, -56, 77⟩, ⟨38, -56, 76⟩,
  ⟨39, -56, 75⟩, ⟨40, -55, 73⟩, ⟨41, -55, 71⟩, ⟨42, -55, 70⟩, ⟨43, -54, 68⟩,
  ⟨44, -54, 66⟩, ⟨45, -53, 64⟩, ⟨46, -53, 62⟩, ⟨47, -52, 59⟩, ⟨48, -51, 57⟩,
  ⟨49, -50, 54⟩, ⟨50, -49, 51⟩, ⟨51, -48, 48⟩, ⟨52, -47, 45⟩, ⟨53, -46, 42⟩,
  ⟨54, -45, 38⟩, ⟨55, -43, 33⟩, ⟨56, -41, 28⟩, ⟨57, -38, 21⟩, ⟨58, -32, 9⟩]

def Q (u v : ℤ) : ℤ := u^2 + u*v + v^2

def radial (i j : ℤ) : ℤ := Q (2*i-1) (2*j-1)

def valid (r : Row) : Bool := decide (0 < r.count ∧ radial r.first r.j ≤ 9997 ∧
  radial (r.first + (r.count : ℤ) - 1) r.j ≤ 9997)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem row_certificate : rows.all valid = true ∧ (rows.map Row.count).sum = 9078 ∧
    (rows.map Row.j).Nodup := by decide

private theorem firstRow_mem : firstRow ∈ rows := by
  change firstRow ∈ firstRow :: _
  exact List.mem_cons_self

-- The table has now been checked. Further proofs use its mathematical interface.
attribute [local irreducible] rows

private theorem between {a x b v : ℤ} (ha : a ≤ x) (hb : x ≤ b)
    (h₁ : Q a v ≤ 9997) (h₂ : Q b v ≤ 9997) : Q x v ≤ 9997 := by
  unfold Q at *
  by_cases h : x+a+v ≤ 0
  · have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha) h
    nlinarith only [hh,h₁]
  · have hh := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b+x+v by omega)
    nlinarith only [hh,h₂]

def rowIndices (r : Row) : Finset (ℤ × ℤ) :=
  (Finset.range r.count).image (fun n : ℕ => (r.first + (n : ℤ), r.j))

def indices : List Row → Finset (ℤ × ℤ)
  | [] => ∅
  | r :: tail => rowIndices r ∪ indices tail

private theorem mem_indices (p : ℤ × ℤ) (rs : List Row) :
    p ∈ indices rs ↔ ∃ r ∈ rs, p ∈ rowIndices r := by
  induction rs with
  | nil => simp [indices]
  | cons a tail ih =>
    simp only [indices, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨r,hr,h⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨r,Or.inr hr,h⟩
    · rintro ⟨r,hr,h⟩
      rcases hr with rfl | hr
      · exact Or.inl h
      · exact Or.inr ⟨r,hr,h⟩

private theorem row_level {p : ℤ × ℤ} {r : Row} (hp : p ∈ rowIndices r) : p.2 = r.j := by
  obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hp
  rfl

private theorem row_card (r : Row) : (rowIndices r).card = r.count := by
  have hinj : Function.Injective (fun n : ℕ => (r.first + (n : ℤ),r.j)) := by
    intro a b hab
    have h : r.first + (a : ℤ) = r.first + (b : ℤ) := congrArg Prod.fst hab
    exact_mod_cast add_left_cancel h
  rw [rowIndices, Finset.card_image_of_injective _ hinj, Finset.card_range]

private theorem count_indices (rs : List Row) (h : (rs.map Row.j).Nodup) :
    (indices rs).card = (rs.map Row.count).sum := by
  induction rs with
  | nil => simp [indices]
  | cons r rs ih =>
    obtain ⟨hnot,htail⟩ := List.nodup_cons.mp h
    have hd : Disjoint (rowIndices r) (indices rs) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      obtain ⟨s,hs,hps⟩ := (mem_indices p rs).mp hq
      exact hnot (List.mem_map.mpr ⟨s,hs,(row_level hps).symm.trans (row_level hp)⟩)
    simp only [indices,Finset.card_union_of_disjoint hd,row_card,List.map_cons,List.sum_cons,ih htail]

private theorem row_bounds {r : Row} (hr : r ∈ rows) :
    0 < r.count ∧ radial r.first r.j ≤ 9997 ∧
      radial (r.first + (r.count : ℤ) - 1) r.j ≤ 9997 := by
  have all_valid (rs : List Row) (hall : rs.all valid = true) (a : Row) (ha : a ∈ rs) :
      valid a = true := List.all_eq_true.mp hall a ha
  exact of_decide_eq_true (all_valid rows row_certificate.1 r hr)

attribute [local irreducible] indices

private theorem radial_le {p : ℤ × ℤ} (hp : p ∈ indices rows) : radial p.1 p.2 ≤ 9997 := by
  obtain ⟨r,hr,hp⟩ := (mem_indices p rows).mp hp
  change p ∈ (Finset.range r.count).image (fun n : ℕ => (r.first + (n : ℤ),r.j)) at hp
  obtain ⟨n,hn,hpn⟩ := Finset.mem_image.mp hp
  rw [← hpn]
  have good := row_bounds hr
  have hn' := Finset.mem_range.mp hn
  change Q (2*(r.first+(n:ℤ))-1) (2*r.j-1) ≤ 9997
  exact between (a := 2*r.first-1) (b := 2*(r.first+(r.count:ℤ)-1)-1)
    (by omega) (by omega) good.2.1 good.2.2

/-- Standard unit triangular lattice, written as complex coordinates. -/
noncomputable def point (p : ℤ × ℤ) : ℂ :=
  ⟨(p.1 : ℝ) + (p.2 : ℝ)/2, (p.2 : ℝ)*Real.sqrt 3/2⟩

noncomputable def center : ℂ := ⟨3/4,Real.sqrt 3/4⟩

private theorem point_dist_sq (p q : ℤ × ℤ) :
    dist (point p) (point q)^2 = (Q (p.1-q.1) (p.2-q.2) : ℝ) := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
  simp only [point, Q, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_sub]
  linear_combination (((p.2:ℝ)-(q.2:ℝ))^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private theorem point_radius_sq (p : ℤ × ℤ) :
    4 * dist (point p) center^2 = (radial p.1 p.2 : ℝ) := by
  rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
  simp only [point, center, radial, Q, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_sub,
    Int.cast_ofNat, Int.cast_one]
  linear_combination ((2*(p.2:ℝ)-1)^2/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

private theorem separated (p q : ℤ × ℤ) (hne : p ≠ q) : 1 ≤ dist (point p) (point q) := by
  have hdiff : p.1-q.1 ≠ 0 ∨ p.2-q.2 ≠ 0 := by
    by_contra! h
    exact hne (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
  have qpos {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) : 0 < Q a b := by
    have hsum : 0 < a^2+b^2 := by
      rcases hne with ha | hb
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
    unfold Q
    nlinarith only [hsum,sq_nonneg (a+b)]
  have hpos := qpos hdiff
  have hq : 1 ≤ Q (p.1-q.1) (p.2-q.2) := by omega
  apply (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) dist_nonneg).mp
  rw [one_pow, point_dist_sq]
  exact_mod_cast hq

private theorem point_injective : Function.Injective point := by
  intro p q he
  by_contra h
  have hs := separated p q h
  rw [he,dist_self] at hs
  linarith

noncomputable def configuration : Finset ℂ := (indices rows).image point

theorem mem_configuration {z : ℂ} :
    z ∈ configuration ↔ ∃ p ∈ indices rows, point p = z := by
  unfold configuration
  exact Finset.mem_image

private theorem point_mem {p : ℤ × ℤ} (hp : p ∈ indices rows) : point p ∈ configuration :=
  mem_configuration.mpr ⟨p,hp,rfl⟩

attribute [local irreducible] configuration

theorem configuration_card : configuration.card = 9078 := by
  rw [configuration,Finset.card_image_of_injective _ point_injective,
    count_indices rows row_certificate.2.2,row_certificate.2.1]

theorem configuration_separated {z w : ℂ} (hz : z ∈ configuration) (hw : w ∈ configuration)
    (hne : z ≠ w) : 1 ≤ dist z w := by
  obtain ⟨p,_,hpz⟩ := mem_configuration.mp hz
  obtain ⟨q,_,hqw⟩ := mem_configuration.mp hw
  rw [← hpz, ← hqw]
  exact separated p q (fun h => hne (hpz.symm.trans ((congrArg point h).trans hqw)))

theorem configuration_attains_unit :
    ∃ z ∈ configuration, ∃ w ∈ configuration, dist z w = 1 := by
  have hp : (25,(-57:ℤ)) ∈ rowIndices firstRow :=
    Finset.mem_image.mpr ⟨0, by decide, by decide⟩
  have hq : (26,(-57:ℤ)) ∈ rowIndices firstRow :=
    Finset.mem_image.mpr ⟨1, by decide, by decide⟩
  have hz := point_mem ((mem_indices (25,-57) rows).mpr ⟨firstRow,firstRow_mem,hp⟩)
  have hw := point_mem ((mem_indices (26,-57) rows).mpr ⟨firstRow,firstRow_mem,hq⟩)
  refine ⟨point (25,-57),hz,point (26,-57),hw,?_⟩
  have hsq := point_dist_sq (25,-57) (26,-57)
  norm_num [Q] at hsq
  rcases hsq with h | h
  · exact h
  · linarith [dist_nonneg (x := point (25,-57)) (y := point (26,-57))]

theorem in_disk (z : ℂ) (hz : z ∈ configuration) : dist z center ≤ Real.sqrt 9997/2 := by
  obtain ⟨p,hp,hpz⟩ := mem_configuration.mp hz
  rw [← hpz]
  have hq : (radial p.1 p.2 : ℝ) ≤ 9997 := by exact_mod_cast radial_le hp
  rw [← point_radius_sq p] at hq
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ Real.sqrt 9997/2)).mp
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9997)]
  nlinarith only [hq]

theorem configuration_diameter : Metric.diam (configuration : Set ℂ) ≤ Real.sqrt 9997 := by
  apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
  intro z hz w hw
  change z ∈ configuration at hz
  change w ∈ configuration at hw
  have ha := in_disk z hz
  have hb : dist center w ≤ Real.sqrt 9997/2 := (dist_comm center w).le.trans (in_disk w hw)
  exact (dist_triangle z center w).trans (by linarith only [ha,hb])

theorem diameter_lt_hundred : Real.sqrt 9997 < 100 := by
  apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 100)).mp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 9997)]
  norm_num

#print axioms configuration_card
#print axioms configuration_attains_unit
#print axioms configuration_separated
#print axioms configuration_diameter

end W57.Disk9078




namespace W57.Disk9078

set_option maxRecDepth 4096
attribute [local irreducible] configuration indices rows

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def comparator : Finset Plane :=
  configuration.image Complex.orthonormalBasisOneI.repr

/-- This is the minimum-distance condition of Erdős 99, with ordinary
explicit point binders. A unit distance is attained. -/
def minimumOne (A : Finset Plane) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) ∧
  (∃ p ∈ A, ∃ q ∈ A, dist p q = 1)

private theorem mem_comparator {p : Plane} :
    p ∈ comparator ↔ ∃ z ∈ configuration, Complex.orthonormalBasisOneI.repr z = p := by
  unfold comparator
  exact Finset.mem_image

attribute [local irreducible] comparator

theorem plane_card : comparator.card = 9078 := by
  rw [comparator, Finset.card_image_of_injective _ Complex.orthonormalBasisOneI.repr.injective,
    configuration_card]

theorem plane_minimum : minimumOne comparator := by
  constructor
  · intro p hp q hq hne
    obtain ⟨z,hz,hzp⟩ := mem_comparator.mp hp
    obtain ⟨w,hw,hwq⟩ := mem_comparator.mp hq
    rw [← hzp, ← hwq, Complex.orthonormalBasisOneI.repr.dist_map]
    exact configuration_separated hz hw (fun h => hne (hzp.symm.trans
      ((congrArg Complex.orthonormalBasisOneI.repr h).trans hwq)))
  · obtain ⟨z,hz,w,hw,hu⟩ := configuration_attains_unit
    exact ⟨Complex.orthonormalBasisOneI.repr z, mem_comparator.mpr ⟨z,hz,rfl⟩,
      Complex.orthonormalBasisOneI.repr w, mem_comparator.mpr ⟨w,hw,rfl⟩,
      (Complex.orthonormalBasisOneI.repr.dist_map z w).trans hu⟩

theorem plane_diameter : Metric.diam (comparator : Set Plane) ≤ Real.sqrt 9997 := by
  apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
  intro p hp q hq
  change p ∈ comparator at hp
  change q ∈ comparator at hq
  obtain ⟨z,hz,hzp⟩ := mem_comparator.mp hp
  obtain ⟨w,hw,hwq⟩ := mem_comparator.mp hq
  rw [← hzp, ← hwq, Complex.orthonormalBasisOneI.repr.dist_map]
  have hb := Metric.dist_le_diam_of_mem (s := (configuration : Set ℂ))
    configuration.finite_toSet.isBounded hz hw
  exact hb.trans configuration_diameter

/-- Every global optimizer at cardinality 9078 satisfies the concrete strict
diameter bound, even if the optimizer itself has no lattice support. -/
theorem optimizer_bound {A : Finset Plane}
    (hmin : IsMinOn (fun B : Finset Plane => Metric.diam (B : Set Plane))
      {B : Finset Plane | B.card = 9078 ∧ minimumOne B} A) :
    Metric.diam (A : Set Plane) ≤ Real.sqrt 9997 ∧ Metric.diam (A : Set Plane) < 100 := by
  have hcomp : comparator ∈ {B : Finset Plane | B.card = 9078 ∧ minimumOne B} :=
    ⟨plane_card,plane_minimum⟩
  have h := (hmin hcomp).trans plane_diameter
  exact ⟨h, h.trans_lt diameter_lt_hundred⟩

end W57.Disk9078





/-! Exact-cardinality trial configurations for the canonical Erdős 99 minimization. -/

open Set Metric

namespace W57.Disk9078

/-- The planar certificate uses the same minimum-distance predicate as the upstream problem. -/
theorem minimumOne_iff_hasMinDist1 (A : Finset Plane) :
    minimumOne A ↔ Erdos99.HasMinDist1 A := Iff.rfl

/-- Keep a prescribed unit-distance pair when selecting any smaller admissible cardinality. -/
theorem subset_with_unit_pair {C : Finset Plane} (hC : Erdos99.HasMinDist1 C)
    {p q : Plane} (hp : p ∈ C) (hq : q ∈ C) (hpq : dist p q = 1)
    {n : ℕ} (hn : 2 ≤ n) (hcard : n ≤ C.card) :
    ∃ B ⊆ C, B.card = n ∧ p ∈ B ∧ q ∈ B ∧ Erdos99.HasMinDist1 B := by
  classical
  have hpq' : p ≠ q := by
    rintro rfl
    simpa using hpq
  have hpair : ({p,q} : Finset Plane) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  obtain ⟨B,hkeep,hsub,hsize⟩ := Finset.exists_subsuperset_card_eq hpair
    (by simpa only [Finset.card_pair hpq'] using hn) hcard
  have hpB : p ∈ B := hkeep (by simp)
  have hqB : q ∈ B := hkeep (by simp)
  exact ⟨B,hsub,hsize,hpB,hqB,
    fun x hx y hy hxy => hC.1 x (hsub hx) y (hsub hy) hxy,
    p,hpB,q,hqB,hpq⟩

/-- An optimizer at cardinality `n` is bounded by the diameter of every admissible
trial configuration with at least `n` points, provided `n ≥ 2`. -/
theorem optimizer_le_of_larger_trial {A C : Finset Plane} {n : ℕ}
    (hmin : IsMinOn (fun B : Finset Plane => diam (B : Set Plane))
      {B : Finset Plane | B.card = n ∧ Erdos99.HasMinDist1 B} A)
    (hC : Erdos99.HasMinDist1 C) (hn : 2 ≤ n) (hcard : n ≤ C.card) :
    diam (A : Set Plane) ≤ diam (C : Set Plane) := by
  obtain ⟨p,hp,q,hq,hpq⟩ := hC.2
  obtain ⟨B,hsub,hsize,_,_,hB⟩ := subset_with_unit_pair hC hp hq hpq hn hcard
  have hmem : B ∈ {B : Finset Plane | B.card = n ∧ Erdos99.HasMinDist1 B} := ⟨hsize,hB⟩
  exact (hmin hmem).trans (diam_mono (Finset.coe_subset.mpr hsub) C.finite_toSet.isBounded)

/-- Every canonical minimizer at each cardinality from 2 through 9078 has diameter
at most `√9997`, strictly below 100. -/
theorem canonical_optimizer_bound {A : Finset Plane} {n : ℕ} (hn : 2 ≤ n) (hN : n ≤ 9078)
    (hmin : IsMinOn (fun B : Finset Plane => diam (B : Set Plane))
      {B : Finset Plane | B.card = n ∧ Erdos99.HasMinDist1 B} A) :
    diam (A : Set Plane) ≤ Real.sqrt 9997 ∧ diam (A : Set Plane) < 100 := by
  have h := optimizer_le_of_larger_trial hmin ((minimumOne_iff_hasMinDist1 _).mp plane_minimum)
    hn (by simpa only [plane_card] using hN)
  exact ⟨h.trans plane_diameter, (h.trans plane_diameter).trans_lt diameter_lt_hundred⟩

/-- An actual minimizer of diameter above `√9997` must have at least 9079 points. -/
theorem card_ge_9079_of_large_diameter {A : Finset Plane} {n : ℕ} (hc : A.card = n)
    (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset Plane => diam (B : Set Plane))
      {B : Finset Plane | B.card = n ∧ Erdos99.HasMinDist1 B} A)
    (hD : Real.sqrt 9997 < diam (A : Set Plane)) : 9079 ≤ n := by
  obtain ⟨p,hp,q,hq,hpq⟩ := hA.2
  have hpq' : p ≠ q := by
    rintro rfl
    simpa using hpq
  have hn := Finset.one_lt_card.mpr ⟨p,hp,q,hq,hpq'⟩
  rw [hc] at hn
  by_contra! hsmall
  exact hD.not_ge (canonical_optimizer_bound hn (by omega) hmin).1

#print axioms canonical_optimizer_bound
#print axioms card_ge_9079_of_large_diameter

end W57.Disk9078


#print axioms W57.Disk9078.optimizer_bound
#eval Lean.versionString
