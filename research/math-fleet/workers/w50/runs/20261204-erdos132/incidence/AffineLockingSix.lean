import CircleComparisonDet
import AffineLockingWitness

namespace Erdos132.AffineLockingSix

open Finset Erdos132.CollinearRare Erdos132.AffineLockingWitness
open Erdos132.AffineEqualityRigidity (displacement squared)
open scoped Classical

noncomputable def wedge (e f : Edge) : ℝ :=
  CircleComparisonDet.wedge (displacement e).1 (displacement e).2
    (displacement f).1 (displacement f).2

/-- Three different unoriented displacements realizing just one distance
give two independent comparisons on at most six of the original sites. -/
theorem six_sites {A : Finset Plane} (e f g : Edge)
    (he : e ∈ A.offDiag) (hf : f ∈ A.offDiag) (hg : g ∈ A.offDiag)
    (ef : dist e.1 e.2=dist f.1 f.2) (eg : dist e.1 e.2=dist g.1 g.2)
    (uv : wedge e f≠0) (uw : wedge e g≠0) (vw : wedge f g≠0) :
    ∃ B ⊆ A, B.card≤6 ∧ Valid B (f,e) ∧ Valid B (g,e) ∧
      determinant (f,e) (g,e)≠0 := by
  classical
  have nr (h : Edge) (hh : dist e.1 e.2=dist h.1 h.2) :
      (displacement h).1^2+(displacement h).2^2=(displacement e).1^2+(displacement e).2^2 :=
    (squared h).trans ((congrArg (fun t : ℝ => t^2) hh.symm).trans (squared e).symm)
  have indep : determinant (f,e) (g,e)≠0 := CircleComparisonDet.independent
    (fun _ _ h => mul_eq_zero.mp h)
    (displacement e).1 (displacement e).2 (displacement f).1 (displacement f).2
    (displacement g).1 (displacement g).2 (nr f ef) (nr g eg) uv uw vw
  let sites (k : Edge) : Finset Plane := {k.1,k.2}
  let B := (sites e ∪ sites f) ∪ sites g
  have inside (k : Edge) (hk : k ∈ A.offDiag) : sites k ⊆ A := by
    intro z hz
    rcases (show z=k.1 ∨ z=k.2 by simpa only [sites,mem_insert,mem_singleton] using hz) with h | h
    · simpa only [h] using (mem_offDiag.mp hk).1
    · simpa only [h] using (mem_offDiag.mp hk).2.1
  have fit (k : Edge) (hk : k ∈ A.offDiag) (want : sites k ⊆ B) : k ∈ B.offDiag :=
    mem_offDiag.mpr ⟨want (by simp [sites]),want (by simp [sites]),(mem_offDiag.mp hk).2.2⟩
  have eb : e ∈ B.offDiag := fit e he (subset_trans subset_union_left subset_union_left)
  have fb : f ∈ B.offDiag := fit f hf (subset_trans subset_union_right subset_union_left)
  have gb : g ∈ B.offDiag := fit g hg subset_union_right
  refine ⟨B,union_subset (union_subset (inside e he) (inside f hf)) (inside g hg),?_,
    ⟨fb,eb,ef.symm⟩,⟨gb,eb,eg.symm⟩,indep⟩
  have a : (sites e).card≤2 := card_le_two
  have b : (sites f).card≤2 := card_le_two
  have c : (sites g).card≤2 := card_le_two
  have ab := card_union_le (sites e) (sites f)
  have abc := card_union_le (sites e ∪ sites f) (sites g)
  change ((sites e ∪ sites f) ∪ sites g).card≤6
  omega

end Erdos132.AffineLockingSix

#print axioms Erdos132.AffineLockingSix.six_sites
