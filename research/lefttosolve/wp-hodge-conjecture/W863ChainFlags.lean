import W863JointFlags
import W863FlagGeometry

/-! # Invertible flags put all simplex images in the good region of the product cutoff -/

namespace W863ChainFlags

open OMA.S_wp_hodge_conjecture W863SegreCalculus W863SegreProduct W863FlagData
open W863LinearPlanes W863PlanePresentation W863FlagGeometry W863JointFlags
open scoped BigOperators

/-- Apply the two invertible flag matrices to nonzero homogeneous representatives. -/
theorem mulVec_ne_zero {n : ℕ} (A : Frame n) (hA : A.det ≠ 0)
    (v : Coordinates n) (hv : v ≠ 0) : A.mulVec v ≠ 0 := by
  intro zero
  apply hv
  have h := congrArg (fun y : Coordinates n => (A⁻¹).mulVec y) zero
  simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
    Matrix.one_mulVec, Matrix.mulVec_zero] using h

/-- If the first nonzero positions have excessively large sum, their preceding
zero rows contain a split of exactly k+1 indices. -/
theorem first_indices_le {n m k : ℕ} (A : Frames n m)
    (v : Coordinates n) (w : Coordinates m)
    (avoid : ∀ q : Split n m k,
      ¬ (killsPrefix A.1 q.val.1.val (Nat.le_of_lt_succ q.val.1.isLt) v ∧
         killsPrefix A.2 q.val.2.val (Nat.le_of_lt_succ q.val.2.isLt) w))
    (i : Fin (n+1)) (j : Fin (m+1))
    (left : ∀ a, a < i → A.1.mulVec v a = 0)
    (right : ∀ b, b < j → A.2.mulVec w b = 0) : i.val + j.val ≤ k := by
  by_contra h
  let r := min i.val (k+1)
  let s := k+1-r
  have ri : r ≤ i.val := min_le_left _ _
  have rk : r ≤ k+1 := min_le_right _ _
  have sj : s ≤ j.val := by dsimp [r, s]; omega
  have size : r+s = k+1 := by dsimp [s]; omega
  let q : Split n m k := ⟨(⟨r, by have hi := i.isLt; omega⟩,
    ⟨s, by have hj := j.isLt; omega⟩), size⟩
  apply avoid q
  constructor
  · intro hidx
    apply left
    change hidx.val < i.val
    exact lt_of_lt_of_le hidx.isLt ri
  · intro hidx
    apply right
    change hidx.val < j.val
    exact lt_of_lt_of_le hidx.isLt sj

theorem good_columns {n m k : ℕ} {c : Chain (2*k) (HSpace (dim n m))}
    {A : Frames n m} (hA : A ∈ openFrames n m)
    (away : ∀ (i : Tag c) z, chart i z ≠ A)
    (s : ↥c.support) (p : Fin (n+1)) (b : Fin (m+1)) (u : Param (2*k))
    (hp : leftColumn s.val p u p ≠ 0) (hb : rightColumn s.val b u b ≠ 0) :
    ∃ i : Fin (n+1), ∃ j : Fin (m+1), i.val+j.val ≤ k ∧
      A.1.mulVec (leftColumn s.val p u) i ≠ 0 ∧ A.2.mulVec (rightColumn s.val b u) j ≠ 0 := by
  let v := leftColumn s.val p u
  let w := rightColumn s.val b u
  have hv : v ≠ 0 := fun eq => hp (congrFun eq p)
  have hw : w ≠ 0 := fun eq => hb (congrFun eq b)
  obtain ⟨i, hi, left⟩ := first_nonzero (A.1.mulVec v) (mulVec_ne_zero A.1 hA.1 v hv)
  obtain ⟨j, hj, right⟩ := first_nonzero (A.2.mulVec w) (mulVec_ne_zero A.2 hA.2 w hw)
  exact ⟨i, j, first_indices_le A v w (fun q =>
    no_simultaneous_zero away q s p b u hp hb) i j left right, hi, hj⟩

/-- One pair of invertible flags works for all points of all simplices carrying
nonzero coefficients in the finite chain. Representatives and pivot charts may
vary with the point, as permitted by projectivization. -/
theorem good_flags {n m k : ℕ} (c : Chain (2*k) (HSpace (dim n m)))
    (supported : ChainIn (W863SegreProduct.image (Full n) (Full m)) c) (smooth : IsSmoothChain c) :
    ∃ A ∈ openFrames n m, ∀ s, c s ≠ 0 → ∀ t : BarySimplex (2*k),
      ∃ v : Coordinates n, ∃ w : Coordinates m, v ≠ 0 ∧ w ≠ 0 ∧
        projPt v = leftTrace n m (s t) ∧ projPt w = rightTrace n m (s t) ∧
        ∃ i : Fin (n+1), ∃ j : Fin (m+1), i.val+j.val ≤ k ∧
          A.1.mulVec v i ≠ 0 ∧ A.2.mulVec w j ≠ 0 := by
  classical
  obtain ⟨A, hA, away⟩ := frames_avoiding_charts c smooth
  refine ⟨A, hA, ?_⟩
  intro s hs t
  have tr := traces_of_mem (Full n) (Full m)
    (fun x hx => trace_projectivize _ ⟨x,hx⟩) (fun y hy => trace_projectivize _ ⟨y,hy⟩)
    (supported s hs t)
  let x : Full n := ⟨leftTrace n m (s t), tr.1⟩
  let y : Full m := ⟨rightTrace n m (s t), tr.2.1⟩
  obtain ⟨p, hp⟩ := exists_chart _ x
  obtain ⟨b, hb⟩ := exists_chart _ y
  let sx : ↥c.support := ⟨s, Finsupp.mem_support_iff.mpr hs⟩
  let u : Param (2*k) := fun i => t.val i.succ
  have left : leftColumn s p u = column x.val p := leftColumn_on s (smooth s hs) p t
  have right : rightColumn s b u = column y.val b := rightColumn_on s (smooth s hs) b t
  have lv : leftColumn sx.val p u p ≠ 0 := by change leftColumn s p u p ≠ 0; rwa [left]
  have rv : rightColumn sx.val b u b ≠ 0 := by change rightColumn s b u b ≠ 0; rwa [right]
  have result := good_columns hA away sx p b u lv rv
  change ∃ i : Fin (n+1), ∃ j : Fin (m+1), i.val+j.val ≤ k ∧
    A.1.mulVec (leftColumn s p u) i ≠ 0 ∧ A.2.mulVec (rightColumn s b u) j ≠ 0 at result
  rw [left, right] at result
  exact ⟨column x.val p, column y.val b, column_ne_zero _ x p hp, column_ne_zero _ y b hb,
    projPt_column _ x p hp, projPt_column _ y b hb, result⟩

end W863ChainFlags
