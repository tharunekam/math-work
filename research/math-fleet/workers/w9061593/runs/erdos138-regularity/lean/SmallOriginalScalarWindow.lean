import Mathlib

open scoped Pointwise
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- Use integer representatives for all radius bounds, even if an interval wraps. -/
noncomputable def scalarArc (p r : ℕ) : Finset (ZMod p) :=
  (Icc (-(r:ℤ)) (r:ℤ)).image (fun z : ℤ => (z : ZMod p))

noncomputable def scalarWindow (p L : ℕ) : Finset (ZMod p) :=
  (range L).image (fun j : ℕ => (j : ZMod p))

theorem scalar_arc_size (p r : ℕ) : (scalarArc p r).card ≤ 2*r+1 := by
  apply card_image_le.trans
  rw [Int.card_Icc]
  omega

theorem scalar_window_size {p L : ℕ} (short : L ≤ p) : (scalarWindow p L).card=L := by
  classical
  unfold scalarWindow
  rw [card_image_iff.mpr,card_range]
  intro i hi j hj eq
  have vi := ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le short)
  have vj := ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le short)
  simpa only [vi,vj] using congrArg ZMod.val eq

theorem window_differences_in_original_arc (p L : ℕ) :
    scalarWindow p L-scalarWindow p L ⊆ scalarArc p L := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  refine mem_image.mpr ⟨(i:ℤ)-(j:ℤ),mem_Icc.mpr ⟨?_,?_⟩,by simp⟩
  · have := mem_range.mp hj
    omega
  · have := mem_range.mp hi
    omega

private theorem scalar_arc_add (p r s : ℕ) {x y : ZMod p}
    (hx : x ∈ scalarArc p r) (hy : y ∈ scalarArc p s) : x+y ∈ scalarArc p (r+s) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rcases mem_Icc.mp hi with ⟨il,iu⟩
  rcases mem_Icc.mp hj with ⟨jl,ju⟩
  refine mem_image.mpr ⟨i+j,mem_Icc.mpr ⟨by push_cast; omega,by push_cast; omega⟩,by simp⟩

private theorem scalar_arc_sub (p r s : ℕ) {x y : ZMod p}
    (hx : x ∈ scalarArc p r) (hy : y ∈ scalarArc p s) : x-y ∈ scalarArc p (r+s) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rcases mem_Icc.mp hi with ⟨il,iu⟩
  rcases mem_Icc.mp hj with ⟨jl,ju⟩
  refine mem_image.mpr ⟨i-j,mem_Icc.mpr ⟨by push_cast; omega,by push_cast; omega⟩,by simp⟩

theorem original_window_balanced_arc (p L q : ℕ) :
    let Q := scalarWindow p L-scalarWindow p L
    q • Q-q • Q ⊆ scalarArc p (q*L+q*L) := by
  classical
  intro Q
  have sums (k : ℕ) : k • Q ⊆ scalarArc p (k*L) := by
    induction k with
    | zero =>
      intro x hx
      have e : x=0 := by simpa using hx
      subst x
      exact mem_image.mpr ⟨0,by simp,by simp⟩
    | succ k ih =>
      rw [succ_nsmul,Nat.succ_mul]
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      exact scalar_arc_add _ _ _ (ih ha) (window_differences_in_original_arc p L hb)
  intro v hv
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hv
  exact scalar_arc_sub _ _ _ (sums _ ha) (sums _ hb)

/-- The test excludes every balanced q-relation using at most 4 q L + 1
target residues; cardinality never depends on the vector output dimension. -/
theorem original_window_balanced_size (p L q : ℕ) :
    let Q := scalarWindow p L-scalarWindow p L
    (q • Q-q • Q).card ≤ 4*q*L+1 := by
  intro Q
  calc
    _ ≤ (scalarArc p (q*L+q*L)).card := card_le_card (original_window_balanced_arc p L q)
    _ ≤ 2*(q*L+q*L)+1 := scalar_arc_size _ _
    _ = _ := by ring

end E138Regularity.PhysicalProbeSampling
