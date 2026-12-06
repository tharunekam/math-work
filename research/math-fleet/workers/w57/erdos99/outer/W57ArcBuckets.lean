import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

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
