import W863NearestPoints
import W863ProjectiveEuclidean
import W863MatrixEquations

/-! The graph of the nearest projector point on a tube, expressed by real
polynomial distances and the finite real equations for the projective set.
The competitor in the minimizing inequality ranges over all matrices. -/
namespace W863ProjectiveNearest

open Set Metric OMA.S_wp_hodge_conjecture W863RealEquations W863ProjectiveEuclidean
open scoped BigOperators ContDiff

variable {n d : ℕ} {X : Set (HSpace n)}

noncomputable def squaredDistance (A B : HSpace n) : ℝ :=
  ∑ i : Index n, (realCoordinates A i - realCoordinates B i)^2

theorem squaredDistance_eq (A B : HSpace n) :
    squaredDistance A B = dist (e n A) (e n B)^2 := (dist_sq n A B).symm

private theorem distance_order (A B C : HSpace n) :
    squaredDistance A B ≤ squaredDistance A C ↔ dist (e n A) (e n B) ≤ dist (e n A) (e n C) := by
  rw [squaredDistance_eq, squaredDistance_eq]
  exact sq_le_sq₀ dist_nonneg dist_nonneg

/-- One finite real polynomial system and one positive radius work for
every query. Within the tube, the minimizing formula selects just one
point, and changes of query move that point by at most twice as far. -/
theorem graph {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ equations : Finset (MvPolynomial (Index n) ℝ), ∃ δ : ℝ, 0 < δ ∧
      ∃ p : HSpace n → HSpace n,
      (∀ A, A ∈ X ↔ ∀ f ∈ equations, MvPolynomial.eval (realCoordinates A) f = 0) ∧
      (∀ A, p A ∈ X) ∧ (∀ A ∈ X, p A = A) ∧
      (∀ A, (∃ C ∈ X, squaredDistance A C < δ^2) → ∀ B, B = p A ↔
        (∀ f ∈ equations, MvPolynomial.eval (realCoordinates B) f = 0) ∧
        ∀ C, (∀ f ∈ equations, MvPolynomial.eval (realCoordinates C) f = 0) →
          squaredDistance A B ≤ squaredDistance A C) ∧
      ∀ A B, (∃ C ∈ X, squaredDistance A C < δ^2) → (∃ C ∈ X, squaredDistance B C < δ^2) →
        dist (e n (p A)) (e n (p B)) ≤ 2 * dist (e n A) (e n B) := by
  classical
  obtain ⟨equations, locus⟩ := W863MatrixEquations.finite_real_equations hX.1
  let Z := e n '' X
  have inhabited : Z.Nonempty := hX.2.1.nonempty.image _
  obtain ⟨r, hr, fixed, U, hu, inside, maps⟩ := W863ProjectiveEuclidean.exists_retraction hX
  obtain ⟨δ, pos, p, closest, fixes, unique, lip⟩ := W863NearestPoints.tube_projection
    (compact_image hX) inhabited (hr.of_le (by decide)) fixed hu inside maps
  let P : HSpace n → HSpace n := fun A => (e n).symm (p (e n A))
  have projected (A : HSpace n) : e n (P A) = p (e n A) := (e n).apply_symm_apply _
  have member (B : HSpace n) : e n B ∈ Z ↔ B ∈ X := by
    constructor
    · rintro ⟨C,hC,equal⟩
      exact (e n).injective equal ▸ hC
    · exact fun h => ⟨B,h,rfl⟩
  have near (A : HSpace n) (h : ∃ C ∈ X, squaredDistance A C < δ^2) :
      infDist (e n A) Z < δ := by
    obtain ⟨C,hC,bound⟩ := h
    rw [squaredDistance_eq] at bound
    exact (infDist_le_dist_of_mem ((member C).mpr hC)).trans_lt
      ((sq_lt_sq₀ dist_nonneg pos.le).mp bound)
  refine ⟨equations,δ,pos,P,locus,?_,?_,?_,?_⟩
  · intro A
    apply (member _).mp
    rw [projected]
    exact (closest _).1
  · intro A ha
    apply (e n).injective
    rw [projected, fixes _ ((member A).mpr ha)]
  · intro A ha B
    have eqn : e n B = p (e n A) ↔ B = P A := by
      rw [← projected A]
      exact (e n).injective.eq_iff
    rw [← eqn, ← unique (e n A) (near A ha) (e n B)]
    constructor
    · intro h
      exact ⟨(locus B).mp ((member B).mp h.1), fun C hC =>
        (distance_order A B C).mpr (h.2 _ ((member C).mpr ((locus C).mpr hC)))⟩
    · rintro ⟨hB,minimum⟩
      refine ⟨(member B).mpr ((locus B).mpr hB), ?_⟩
      rintro _ ⟨C,hC,rfl⟩
      exact (distance_order A B C).mp (minimum C ((locus C).mp hC))
  · intro A B ha hb
    rw [projected, projected]
    exact lip _ _ (near A ha) (near B hb)

end W863ProjectiveNearest
