import W863RealConeParameters
import W863ThinPolynomial
import W863PolynomialPullback
import W863PlanePresentation

/-! Recover a single algebraic support from sign presentations of thin
coordinate projections of projector columns. Different parameter values
may require different nonzero columns. Multiplying their finitely many
relations handles all pivot choices simultaneously. -/
namespace W863ProjectorSupport

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863PlanePresentation
open W863RealConeParameters W863PolynomialPullback
open scoped BigOperators

variable {n j : ℕ} {ι : Type*} {X : Set (HSpace n)}

/-- One nonzero polynomial per tuple per fixed column suffices, even if
the choice of nonzero column changes at every parameter value. -/
theorem support_of_column_relations [Nonempty ι] (f : ι → HSpace n)
    (alg : ProjAlg n X) (inside : ∀ t, f t ∈ X)
    (relations : ∀ (p : Fin (n+1)) (a : Fin (j+1+1) ↪ Bool × Fin (n+1)),
      ∃ q : MvPolynomial (Fin (j+1+1)) ℝ, q ≠ 0 ∧
        ∀ x ∈ tupleImage (fun t => column (f t) p) a, MvPolynomial.eval x q = 0) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧ Set.range f ⊆ Y := by
  classical
  let W : Submodule ℂ (Coordinates n) := ⊤
  have full (t : ι) : f t ∈ projectivize W := by
    obtain ⟨P,_,describes⟩ := alg
    obtain ⟨z,hz,eqn,_⟩ := (describes _).mp (inside t)
    exact ⟨z, by trivial, hz, eqn⟩
  let x (t : ι) : projectivize W := ⟨f t,full t⟩
  choose pivot active using fun t => exists_chart W (x t)
  let z (t : ι) := column (f t) (pivot t)
  have nz (t : ι) : z t ≠ 0 := column_ne_zero W (x t) (pivot t) (active t)
  have recovers (t : ι) : projPt (z t) = f t := projPt_column W (x t) (pivot t) (active t)
  have rel (a : Fin (j+1+1) ↪ Bool × Fin (n+1)) :
      ∃ q : MvPolynomial (Fin (j+1+1)) ℝ, q ≠ 0 ∧
        ∀ x ∈ tupleImage z a, MvPolynomial.eval x q = 0 := by
    choose q nonzero vanishes using fun p => relations p a
    refine ⟨∏ p, q p, Finset.prod_ne_zero_iff.mpr (fun p _ => nonzero p), ?_⟩
    rintro y ⟨u,rfl⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (pivot u.1))
      (vanishes (pivot u.1) _ ⟨u,rfl⟩)
  obtain ⟨Y,sub,small,contains⟩ := support_of_real_relations z nz alg
    (fun t => (recovers t).symm ▸ inside t) rel
  exact ⟨Y,sub,small,fun _ hy => by
    obtain ⟨t,rfl⟩ := hy
    exact (recovers t) ▸ contains t⟩

/-- A finite sign presentation and empty interior mechanically supply each
relation. Real scalars suffice to obtain the registered complex bound. -/
theorem support_of_thin_columns [Nonempty ι] (f : ι → HSpace n)
    (alg : ProjAlg n X) (inside : ∀ t, f t ∈ X)
    (presented : ∀ (p : Fin (n+1)) (a : Fin (j+1+1) ↪ Bool × Fin (n+1)),
      Presented (fun x => x ∈ tupleImage (fun t => column (f t) p) a))
    (thin : ∀ (p : Fin (n+1)) (a : Fin (j+1+1) ↪ Bool × Fin (n+1)),
      interior (tupleImage (fun t => column (f t) p) a) = ∅) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧ Set.range f ⊆ Y := by
  apply support_of_column_relations f alg inside
  intro p a
  obtain ⟨k,P,accept,desc⟩ := presented p a
  exact W863ThinPolynomial.relation_of_empty_interior P accept _ desc (thin p a)

end W863ProjectorSupport
