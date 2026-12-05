import GramDeterminantParity
import RamifiedGramResidue

namespace Erdos132.RamifiedPinned

open Erdos132.PlanarGram Erdos132.IntrinsicGramAnchors

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem nonzero_of_odd {d : ℚ} (odd : Odd (padicValRat p d)) : d ≠ 0 := by
  rintro rfl
  obtain ⟨j,hj⟩ := odd
  rw [padicValRat.zero] at hj
  omega

private theorem distinct_label {x y : Plane} {L : ℝ} {b : ℚ} (ne : x ≠ y)
    (metric : L*(b : ℝ) = sqDist x y) : b ≠ 0 := by
  rintro rfl
  rw [Rat.cast_zero,mul_zero] at metric
  exact (sqDist_pos ne).ne' metric.symm

private theorem symmetric_sq (x y : Plane) : sqDist x y=sqDist y x := by
  unfold sqDist
  rw [dist_comm x y]

private theorem normalized_gram_zero (x y z w : Plane) (L : ℝ) (r a b c : ℚ)
    (pos : 0<L) (nr : r ≠ 0)
    (ry : L*(r : ℝ)=sqDist y x) (rz : L*(r : ℝ)=sqDist z x) (rw' : L*(r : ℝ)=sqDist w x)
    (ea : L*(a : ℝ)=sqDist y z) (eb : L*(b : ℝ)=sqDist y w) (ec : L*(c : ℝ)=sqDist z w) :
    reducedGram (4-a/r) (4-b/r) (4-c/r)=0 := by
  have m := gram_eq_zero x y z w
  rw [symmetric_sq x y,symmetric_sq x z,symmetric_sq x w,←ry,←rz,←rw',←ea,←eb,←ec] at m
  have nr' : (r : ℝ) ≠ 0 := by exact_mod_cast nr
  have algebra : (L*(r : ℝ))^3 * (reducedGram (4-a/r) (4-b/r) (4-c/r) : ℝ) =
      gramPolynomial (L*(r : ℝ)) (L*(r : ℝ)) (L*(r : ℝ))
        (L*(a : ℝ)) (L*(b : ℝ)) (L*(c : ℝ)) := by
    unfold reducedGram gramPolynomial
    push_cast
    field_simp [nr']
    ring
  have zero := (mul_eq_zero.mp (algebra.trans m)).resolve_left (pow_ne_zero 3 (mul_ne_zero pos.ne' nr'))
  exact_mod_cast zero

private theorem chord (hp : 2<p) (A : Finset Plane) (o u v x y z : Plane)
    (ho : o ∈ A) (hu : u ∈ A) (hv : v ∈ A) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (L : ℝ) (pos : 0<L) (q : Plane → Plane → ℚ)
    (table : ∀ s ∈ A, ∀ t ∈ A, L*(q s t : ℝ)=sqDist s t)
    (odd : Odd (padicValRat p (discriminant (q u o) (q v o) (q u v))))
    (r : ℚ) (nr : r ≠ 0) (ey : q y x=r) (ez : q z x=r) (yz : y ≠ z) :
    DeeperOdd p r (q y z) ∨ padicNorm p (4-q y z/r)<1 := by
  have nb := distinct_label yz (table y hy z hz)
  obtain ⟨t,repr⟩ := change_of_anchors A o u v x y z ho hu hv hx hy hz L pos q table
    (nonzero_of_odd odd)
  rw [ey,ez] at repr
  have factor : discriminant r r (q y z)=(q y z)*(4*r-q y z) := by unfold discriminant; ring
  rw [factor] at repr
  apply chord_dichotomy hp nr nb
  by_cases n : (q y z)*(4*r-q y z)=0
  · left
    have h := (mul_eq_zero.mp n).resolve_left nb
    linarith
  · right
    exact odd_of_nonzero_square_class (nonzero_of_odd odd) n repr odd

/-- For an actual circle pinned at an occupied site of a commensurable metric
plane set, three occupied points force a chord of strictly larger valuation
opposite in parity to the common radius. This uses every odd ramified prime,
including three. -/
theorem three_neighbors (hp : 2<p) (A : Finset Plane) (o u v x y z w : Plane)
    (ho : o ∈ A) (hu : u ∈ A) (hv : v ∈ A) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hw : w ∈ A) (L : ℝ) (pos : 0<L) (q : Plane → Plane → ℚ)
    (table : ∀ s ∈ A, ∀ t ∈ A, L*(q s t : ℝ)=sqDist s t)
    (odd : Odd (padicValRat p (gramDeterminant (q u o) (q v o) (q u v))))
    (r : ℚ) (nr : r ≠ 0) (ey : q y x=r) (ez : q z x=r) (ew : q w x=r)
    (yz : y ≠ z) (yw : y ≠ w) (zw : z ≠ w) :
    DeeperOdd p r (q y z) ∨ DeeperOdd p r (q y w) ∨ DeeperOdd p r (q z w) := by
  have oddD : Odd (padicValRat p (discriminant (q u o) (q v o) (q u v))) := by
    rw [discriminant_eq_four_gram,padicValRat.mul (by norm_num : (4 : ℚ) ≠ 0) (nonzero_of_odd odd),
      four_unit_value hp,zero_add]
    exact odd
  rcases chord hp A o u v x y z ho hu hv hx hy hz L pos q table oddD r nr ey ez yz with h|a
  · exact Or.inl h
  rcases chord hp A o u v x y w ho hu hv hx hy hw L pos q table oddD r nr ey ew yw with h|b
  · exact Or.inr (Or.inl h)
  rcases chord hp A o u v x z w ho hu hv hx hz hw L pos q table oddD r nr ez ew zw with h|c
  · exact Or.inr (Or.inr h)
  have zero := normalized_gram_zero x y z w L r (q y z) (q y w) (q z w) pos nr
    (ey ▸ table y hy x hx) (ez ▸ table z hz x hx) (ew ▸ table w hw x hx)
    (table y hy z hz) (table y hy w hw) (table z hz w hw)
  exact (gram_not_small hp _ _ _ a b c zero).elim

end Erdos132.RamifiedPinned

#print axioms Erdos132.RamifiedPinned.three_neighbors
