import W863SegreAvoidance
import W863FrameAction
import W863ProductCutoff

/-! # An explicit set of equations and avoiding hyperplanes for the product flag skeleton

In the chosen frames a tensor is supported on an allowed rectangular face exactly when
all entries above the index sum k vanish. Its least nonzero antidiagonal sum cannot
cancel, giving one fixed tuple of k+1 hyperplanes for the entire skeleton. -/

namespace W863SegreAntidiagonal

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1
open W863LinearPlanes W863SegreCalculus W863SegreFactors W863SegreEquations
open W863SegreAvoidance W863FlagData W863FrameAction W863FlagGeometry W863ProductCutoff
open scoped BigOperators

variable {n m : ℕ}

/-- Vanishing above the antidiagonal indexed by k. -/
def HighZero (k : ℕ) (x : Coordinates n) (y : Coordinates m) : Prop :=
  ∀ (i : Fin (n+1)) (j : Fin (m+1)), k < i.val + j.val → x i * y j = 0

private theorem last_nonzero {a : ℕ} (x : Coordinates a) (hx : x ≠ 0) :
    ∃ i, x i ≠ 0 ∧ ∀ j, i < j → x j = 0 := by
  classical
  let S := Finset.univ.filter (fun j : Fin (a+1) => x j ≠ 0)
  have ex : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j, hj⟩ := ex
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  refine ⟨S.max' hS, (Finset.mem_filter.mp (S.max'_mem hS)).2, ?_⟩
  intro i hi
  by_contra h
  exact (not_le_of_gt hi) (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

theorem highZero_iff_face (k : ℕ) (x : Coordinates n) (y : Coordinates m)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    HighZero k x y ↔ ∃ p : Face n m k, x ∈ flagPlane p.val.1 ∧ y ∈ flagPlane p.val.2 := by
  constructor
  · intro high
    obtain ⟨i, hi, xi⟩ := last_nonzero x hx
    obtain ⟨j, hj, yj⟩ := last_nonzero y hy
    have bound : i.val + j.val ≤ k := le_of_not_gt (fun h => (mul_ne_zero hi hj) (high i j h))
    exact ⟨⟨(i,j), bound⟩, xi, yj⟩
  · rintro ⟨p, hxP, hyP⟩ i j above
    by_cases h : p.val.1 < i
    · rw [(mem_flagPlane _ _).mp hxP i h, zero_mul]
    · have hi : i.val ≤ p.val.1.val := le_of_not_gt h
      have hj : p.val.2 < j := by
        by_contra hn
        exact (not_le_of_gt above) ((Nat.add_le_add hi (show j.val ≤ p.val.2.val from le_of_not_gt hn)).trans p.property)
      rw [(mem_flagPlane _ _).mp hyP j hj, mul_zero]

/-- The locus has homogeneous tensor representatives, with the prescribed zero products in the two frames. -/
def locus (k : ℕ) (A : Frames n m) : Set (HSpace (dim n m)) :=
  {M | ∃ z : Coordinates n, ∃ w : Coordinates m, z ≠ 0 ∧ w ≠ 0 ∧
    projPt (tensor z w) = M ∧ HighZero k (A.1.mulVec z) (A.2.mulVec w)}

noncomputable def rowForm {a : ℕ} (l : Coordinates a) : MvPolynomial (Fin (a+1)) ℂ :=
  ∑ i, MvPolynomial.C (l i) * MvPolynomial.X i

theorem homogeneous_rowForm {a : ℕ} (l : Coordinates a) : (rowForm l).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun _i _ => MvPolynomial.isHomogeneous_C_mul_X _ _

theorem eval_rowForm {a : ℕ} (l z : Coordinates a) : MvPolynomial.eval z (rowForm l) = dot l z := by
  simp only [rowForm, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, dot]

/-- Quadrics impose rank one; the remaining homogeneous equations are linear. -/
def equations (k : ℕ) (A : Frames n m) : Set (PolynomialRing n m) :=
  {q | (∃ (i i' : Fin (n+1)) (j j' : Fin (m+1)), q = minorPoly i i' j j') ∨
    ∃ (i : Fin (n+1)) (j : Fin (m+1)), k < i.val + j.val ∧ q = rowForm (tensor (A.1 i) (A.2 j))}

theorem eval_equations (k : ℕ) (A : Frames n m) (u : Coordinates (dim n m)) :
    (∀ q ∈ equations k A, MvPolynomial.eval u q = 0) ↔
      rankOneEquations u ∧ ∀ (i : Fin (n+1)) (j : Fin (m+1)),
        k < i.val + j.val → dot (tensor (A.1 i) (A.2 j)) u = 0 := by
  constructor
  · intro h
    constructor
    · intro i i' j j'
      exact sub_eq_zero.mp ((eval_minor u i i' j j').symm.trans (h _ (Or.inl ⟨i,i',j,j',rfl⟩)))
    · intro i j above
      exact (eval_rowForm _ u).symm.trans (h _ (Or.inr ⟨i,j,above,rfl⟩))
  · rintro ⟨rank, high⟩ q (⟨i,i',j,j',rfl⟩ | ⟨i,j,above,rfl⟩)
    · exact (eval_minor u i i' j j').trans (sub_eq_zero.mpr (rank i i' j j'))
    · exact (eval_rowForm _ u).trans (high i j above)

theorem projAlg_locus (k : ℕ) (A : Frames n m) : ProjAlg (dim n m) (locus k A) := by
  refine ⟨equations k A, ?_, ?_⟩
  · rintro q (⟨i,i',j,j',rfl⟩ | ⟨i,j,_,rfl⟩)
    · exact ⟨2, minor_homogeneous i i' j j'⟩
    · exact ⟨1, homogeneous_rowForm _⟩
  · intro M
    constructor
    · rintro ⟨z,w,hz,hw,eq,high⟩
      refine ⟨tensor z w, tensor_ne_zero hz hw, eq, (eval_equations _ _ _).mpr ⟨tensor_minor z w, ?_⟩⟩
      intro i j above
      exact (dot_tensor (A.1 i) z (A.2 j) w).trans (high i j above)
    · rintro ⟨u,hu,eq,vanish⟩
      obtain ⟨rank, high⟩ := (eval_equations k A u).mp vanish
      obtain ⟨z,_,hz,w,_,hw,he⟩ :=
        (factors_iff (⊤ : Submodule ℂ (Coordinates n)) (⊤ : Submodule ℂ (Coordinates m)) u hu).mpr
          ⟨rank, fun _ => by trivial, fun _ => by trivial⟩
      refine ⟨z,w,hz,hw,(congrArg projPt he).trans eq,?_⟩
      intro i j above
      have h := high i j above
      rw [← he, dot_tensor] at h
      exact h

private theorem frame_ne_zero {a : ℕ} (A : Frame a) (hA : A.det ≠ 0)
    (z : Coordinates a) (hz : z ≠ 0) : A.mulVec z ≠ 0 := by
  let e := frameEquiv A hA
  change e z ≠ 0
  exact fun h => hz (e.injective (h.trans e.map_zero.symm))

/-- The same locus is exactly the union of all allowed inverse-frame coordinate faces. -/
theorem locus_eq_faces (k : ℕ) (A : Frames n m) (hA : A ∈ openFrames n m) :
    locus k A = ⋃ p : Face n m k, W863SegreProduct.image
      (projectivize (inverseFlag A.1 hA.1 p.val.1)) (projectivize (inverseFlag A.2 hA.2 p.val.2)) := by
  ext M
  constructor
  · rintro ⟨z,w,hz,hw,he,high⟩
    obtain ⟨p,hp,hq⟩ := (highZero_iff_face k _ _ (frame_ne_zero _ hA.1 z hz)
      (frame_ne_zero _ hA.2 w hw)).mp high
    exact Set.mem_iUnion.mpr ⟨p,projPt z,⟨z,hp,hz,rfl⟩,projPt w,⟨w,hq,hw,rfl⟩,
      (projPt_tensor z w).symm.trans he⟩
  · intro h
    obtain ⟨p,x,⟨z,hp,hz,ex⟩,y,⟨w,hq,hw,ey⟩,he⟩ := Set.mem_iUnion.mp h
    refine ⟨z,w,hz,hw,?_,(highZero_iff_face k _ _ (frame_ne_zero _ hA.1 z hz)
      (frame_ne_zero _ hA.2 w hw)).mpr ⟨p,hp,hq⟩⟩
    rw [projPt_tensor, ex, ey]
    exact he

theorem locus_subset (k : ℕ) (A : Frames n m) : locus k A ⊆ W863SegreProduct.image (Full n) (Full m) := by
  rintro M ⟨z,w,hz,hw,he,_⟩
  exact ⟨projPt z,⟨z,by trivial,hz,rfl⟩,projPt w,⟨w,by trivial,hw,rfl⟩,
    (projPt_tensor z w).symm.trans he⟩

theorem mem_locus_of_face {k : ℕ} (A : Frames n m) (hA : A ∈ openFrames n m)
    (x : Full n × Full m) (p : Face n m k)
    (hx : (frameAction A.1 hA.1 x.1).val ∈ projectivize (flagPlane p.val.1))
    (hy : (frameAction A.2 hA.2 x.2).val ∈ projectivize (flagPlane p.val.2)) :
    matrixTensor x.1.val x.2.val ∈ locus k A := by
  rw [locus_eq_faces k A hA]
  exact Set.mem_iUnion.mpr ⟨p,x.1.val,(mem_inverseFlag_projectivize _ _ _ _).mpr hx,
    x.2.val,(mem_inverseFlag_projectivize _ _ _ _).mpr hy,rfl⟩

/-- The first k+1 antidiagonal sums detect every homogeneous representative in the locus. -/
theorem detects (k : ℕ) (A : Frames n m) (hA : A ∈ openFrames n m)
    (u : Coordinates (dim n m)) (hu : u ≠ 0) (inside : projPt u ∈ locus k A) :
    ∃ d : Fin (k+1), dot (mixedRow A.1 A.2 d.val) u ≠ 0 := by
  obtain ⟨z,w,hz,hw,he,high⟩ := inside
  obtain ⟨α,hα,scale⟩ := (projPt_eq_iff hu (tensor_ne_zero hz hw)).mp he.symm
  obtain ⟨i,hi,first⟩ := first_nonzero (A.1.mulVec z) (frame_ne_zero _ hA.1 z hz)
  obtain ⟨j,hj,second⟩ := first_nonzero (A.2.mulVec w) (frame_ne_zero _ hA.2 w hw)
  have bound : i.val + j.val ≤ k := le_of_not_gt (fun h => (mul_ne_zero hi hj) (high i j h))
  refine ⟨⟨i.val+j.val,Nat.lt_succ_of_le bound⟩,?_⟩
  change dot (mixedRow A.1 A.2 (i.val+j.val)) u ≠ 0
  rw [dot_scaled _ _ _ α scale, lowest_row A.1 A.2 z w i j first second]
  exact mul_ne_zero hα (mul_ne_zero hi hj)

theorem locus_small (k : ℕ) (A : Frames n m) (hA : A ∈ openFrames n m) :
    SmallSupport (dim n m) k (locus k A) :=
  ⟨projAlg_locus k A, fun d => mixedRow A.1 A.2 d.val, detects k A hA⟩

end W863SegreAntidiagonal
