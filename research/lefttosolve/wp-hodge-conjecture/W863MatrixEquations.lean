import W863RealEquations
import W863PlanePresentation
import W863SegreCalculus
import W863SegreClosed
import Mathlib.RingTheory.Polynomial.Basic

/-! Polynomial equations for a registered projective algebraic set in its
actual matrix coordinates. A nonzero column recovers the projector. This
gives equations on the entries and their complex conjugates without
quantifying over representatives or dividing by a matrix entry. -/
namespace W863MatrixEquations

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863PlanePresentation W863SegreCalculus
open scoped BigOperators

abbrev Index (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev AmbientPoly (n : ℕ) := MvPolynomial (Bool × Index n) ℂ

variable {n : ℕ}

noncomputable abbrev doubled (A : HSpace n) : Bool × Index n → ℂ :=
  W863RealEquations.conjugateCoordinates A

noncomputable def traceEquation (n : ℕ) : AmbientPoly n :=
  (∑ i : Fin (n+1), MvPolynomial.X (false, (i,i))) - 1

noncomputable def columnNorm (j : Fin (n+1)) : AmbientPoly n :=
  ∑ i : Fin (n+1), MvPolynomial.X (false, (i,j)) * MvPolynomial.X (true, (i,j))

noncomputable def columnIdentity (i l j : Fin (n+1)) : AmbientPoly n :=
  MvPolynomial.X (false, (i,l)) * columnNorm j -
    MvPolynomial.X (false, (i,j)) * MvPolynomial.X (true, (l,j))

noncomputable def onColumn (j : Fin (n+1)) (f : MvPolynomial (Fin (n+1)) ℂ) :
    AmbientPoly n := MvPolynomial.rename (fun i => (false, (i,j))) f

theorem eval_trace (A : HSpace n) :
    MvPolynomial.eval (doubled A) (traceEquation n) = trace A - 1 := by
  simp only [traceEquation, map_sub, map_sum, map_one, MvPolynomial.eval_X, doubled, W863RealEquations.conjugateCoordinates, trace]

theorem eval_column (A : HSpace n) (i l j : Fin (n+1)) :
    MvPolynomial.eval (doubled A) (columnIdentity i l j) =
      A (i,l) * (∑ t, A (t,j) * star (A (t,j))) - A (i,j) * star (A (l,j)) := by
  simp only [columnIdentity, columnNorm, map_sub, map_mul, map_sum, MvPolynomial.eval_X, doubled, W863RealEquations.conjugateCoordinates]

theorem eval_onColumn (A : HSpace n) (j : Fin (n+1)) (f : MvPolynomial (Fin (n+1)) ℂ) :
    MvPolynomial.eval (doubled A) (onColumn j f) = MvPolynomial.eval (column A j) f :=
  MvPolynomial.eval_rename _ _ _

private theorem projector_identity (z : Coordinates n) (hz : z ≠ 0) (i l j : Fin (n+1)) :
    MvPolynomial.eval (doubled (projPt z)) (columnIdentity i l j) = 0 := by
  let A := projPt z
  let v := column A j
  rw [eval_column, sub_eq_zero]
  change A (i,l) * (∑ t, v t * star (v t)) = v i * star (v l)
  by_cases h : v = 0
  · simp [h]
  · let a := star (z j) / (∑ t, z t * star (z t))
    have scaled : v = a • z := column_projPt z j
    have ha : a ≠ 0 := fun zero => h (scaled.trans (by rw [zero, zero_smul]))
    have e : projPt v = A := (projPt_eq_iff h hz).mpr ⟨a, ha, fun t => congrFun scaled t⟩
    have entry := congrFun e (i,l)
    change v i * star (v l) / (∑ t, v t * star (v t)) = A (i,l) at entry
    exact ((div_eq_iff (sum_mul_star_ne_zero h)).mp entry).symm

def constraints (P : Set (MvPolynomial (Fin (n+1)) ℂ)) : Set (AmbientPoly n) :=
  {q | q = traceEquation n ∨ (∃ i l j, q = columnIdentity i l j) ∨
    ∃ f ∈ P, ∃ j, q = onColumn j f}

/-- The trace forces at least one nonzero column. The identity for this
column recovers every matrix entry from its homogeneous representative. -/
theorem affine_presentation {X : Set (HSpace n)} (P : Set (MvPolynomial (Fin (n+1)) ℂ))
    (hom : ∀ f ∈ P, ∃ d : ℕ, f.IsHomogeneous d)
    (locus : ∀ x, x ∈ X ↔ ∃ z : Coordinates n, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ P, MvPolynomial.eval z f = 0) (A : HSpace n) :
    A ∈ X ↔ ∀ q ∈ constraints P, MvPolynomial.eval (doubled A) q = 0 := by
  constructor
  · intro ha
    obtain ⟨z,hz,rfl,hp⟩ := (locus A).mp ha
    rintro q (rfl | ⟨i,l,j,rfl⟩ | ⟨f,hf,j,rfl⟩)
    · rw [eval_trace, trace_projPt hz, sub_self]
    · exact projector_identity z hz i l j
    · obtain ⟨d,hd⟩ := hom f hf
      rw [eval_onColumn, column_projPt, W863SegreClosed.eval_smul hd, hp f hf, mul_zero]
  · intro zero
    have tr : trace A = 1 :=
      sub_eq_zero.mp ((eval_trace A).symm.trans (zero _ (Or.inl rfl)))
    obtain ⟨j, hj⟩ : ∃ j : Fin (n+1), column A j ≠ 0 := by
      by_contra! all
      have diag (i : Fin (n+1)) : A (i,i) = 0 := congrFun (all i) i
      have impossible : (0 : ℂ) = 1 := by simpa only [trace, diag, Finset.sum_const_zero] using tr
      exact zero_ne_one impossible
    apply (locus A).mpr
    refine ⟨column A j, hj, ?_, fun f hf =>
      (eval_onColumn A j f).symm.trans (zero _ (Or.inr (Or.inr ⟨f,hf,j,rfl⟩)))⟩
    funext ij
    change A (ij.1,j) * star (A (ij.2,j)) / (∑ t, A (t,j) * star (A (t,j))) = A ij
    apply (div_eq_iff (sum_mul_star_ne_zero hj)).mpr
    exact (sub_eq_zero.mp ((eval_column A ij.1 ij.2 j).symm.trans
      (zero _ (Or.inr (Or.inl ⟨ij.1,ij.2,j,rfl⟩))))).symm

/-- Hilbert's basis theorem removes the possible infinite family of
homogeneous input equations, after passage to ambient matrix coordinates. -/
theorem finite_equations {X : Set (HSpace n)} (alg : ProjAlg n X) :
    ∃ S : Finset (AmbientPoly n), ∀ A : HSpace n, A ∈ X ↔
      ∀ q ∈ S, MvPolynomial.eval (doubled A) q = 0 := by
  classical
  obtain ⟨P,hom,locus⟩ := alg
  let U := constraints P
  obtain ⟨S, spans⟩ := Ideal.fg_of_isNoetherianRing (Ideal.span U)
  refine ⟨S, fun A => ?_⟩
  let K := RingHom.ker (MvPolynomial.eval (doubled A))
  have eqn (T : Set (AmbientPoly n)) :
      (∀ q ∈ T, MvPolynomial.eval (doubled A) q = 0) ↔ Ideal.span T ≤ K := by
    constructor
    · intro vanishes
      apply Ideal.span_le.mpr
      intro q hq
      exact (RingHom.mem_ker (f := MvPolynomial.eval (doubled A)) (r := q)).mpr (vanishes q hq)
    · intro bounded q hq
      exact (RingHom.mem_ker (f := MvPolynomial.eval (doubled A)) (r := q)).mp
        (bounded (Ideal.subset_span hq))
  calc
    A ∈ X ↔ ∀ q ∈ U, MvPolynomial.eval (doubled A) q = 0 := affine_presentation P hom locus A
    _ ↔ Ideal.span U ≤ K := eqn U
    _ ↔ Ideal.span (S : Set (AmbientPoly n)) ≤ K := by rw [spans]
    _ ↔ ∀ q ∈ S, MvPolynomial.eval (doubled A) q = 0 := (eqn (S : Set (AmbientPoly n))).symm

/-- Every registered projective algebraic set is an affine real algebraic
set in the real and imaginary parts of its projector matrix entries. -/
theorem finite_real_equations {X : Set (HSpace n)} (alg : ProjAlg n X) :
    ∃ equations : Finset (MvPolynomial (Bool × Index n) ℝ),
      ∀ A : HSpace n, A ∈ X ↔
        ∀ f ∈ equations, MvPolynomial.eval (W863RealEquations.realCoordinates A) f = 0 := by
  classical
  obtain ⟨S, hS⟩ := finite_equations alg
  obtain ⟨Q, hQ⟩ := W863RealEquations.conjugate_zeros (fun p : ↥S => p.val)
  refine ⟨Finset.univ.image Q, fun A => ?_⟩
  have complexZero : A ∈ X ↔ ∀ p : ↥S, MvPolynomial.eval (doubled A) p.val = 0 := by
    rw [hS A]
    exact ⟨fun h p => h p.val p.property, fun h p hp => h ⟨p,hp⟩⟩
  refine (complexZero.trans (hQ A)).trans ⟨?_, ?_⟩
  · intro h f hf
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hf
    exact h p
  · intro h p
    exact h _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)

end W863MatrixEquations
