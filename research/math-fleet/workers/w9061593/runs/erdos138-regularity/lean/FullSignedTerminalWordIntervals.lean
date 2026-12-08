import FullSignedTerminalPhysicalWords

namespace E138Regularity.Straightening
open Finset Classical

/-- Simultaneous integer affine cuts from a dynamic list, including
the empty list and repeated or constant cuts. -/
theorem listed_integer_cuts_interval (cuts : List SignedInheritedCut) (W : ℕ) :
    let S := (range W).filter (fun j => ∀ c∈cuts, c.lower≤c.line.atIndex (j:ℤ) ∧ c.line.atIndex (j:ℤ)≤c.upper)
    S=∅ ∨ ∃ u v : ℕ, u≤v ∧ v<W ∧ S=Icc u v := by
  classical
  intro S
  let C (i : Fin cuts.length) := cuts.get i
  let T := (range W).filter (fun j : ℕ => ∀ i : Fin cuts.length,
    (C i).lower≤(C i).line.origin+(j:ℤ)*(C i).line.stride ∧
    (C i).line.origin+(j:ℤ)*(C i).line.stride≤(C i).upper)
  have same : S=T := by
    ext j
    simp only [S,T,mem_filter]
    apply and_congr_right
    intro _
    constructor
    · intro h i
      exact h (C i) (List.get_mem _ _)
    · intro h c member
      obtain ⟨i,same⟩ := List.mem_iff_get.mp member
      exact same ▸ h i
  rw [same]
  exact simultaneous_integer_affine_clips W (fun i : Fin cuts.length => (C i).line.origin)
    (fun i => (C i).line.stride) (fun i => (C i).lower) (fun i => (C i).upper)

/-- Every complete signed word on a short terminal block, including its
original finite index cutoff, cuts out the empty set or one contiguous
parameter interval. The number of ancestors is arbitrary, and no ordered
width or implicit choice of modular representative is required. -/
theorem full_signed_word_interval (levels : List PositivePhysicalLevel) (W : ℕ)
    (word : ℤ × List ℤ) (idx : OrdinarySignedLine) (L p x d low high : ℤ) :
    let S := (range W).filter (fun j : ℕ => (0≤idx.atIndex (j:ℤ) ∧ idx.atIndex (j:ℤ)<L) ∧
      SignedTerminalWord levels (x+(j:ℤ)*d) p low high word)
    S=∅ ∨ ∃ u v : ℕ, u≤v ∧ v<W ∧ S=Icc u v := by
  classical
  intro S
  let l : OrdinarySignedLine := ⟨x-word.1*p,d⟩
  have form (j : ℤ) : x+j*d-word.1*p=l.atIndex j := by
    unfold OrdinarySignedLine.atIndex
    dsimp only [l]
    ring
  by_cases keep : (-1≤word.1 ∧ word.1≤1) ∧ word.2∈physicalLiftCandidates levels.length ∧
      levels.length=word.2.length
  · let cuts : List SignedInheritedCut := ⟨idx,0,L-1⟩::⟨l,0,p-1⟩::
      allNormalizedSignedCuts (levels.zip word.2) l low high
    let T := (range W).filter (fun j => ∀ c∈cuts, c.lower≤c.line.atIndex (j:ℤ) ∧ c.line.atIndex (j:ℤ)≤c.upper)
    have same : S=T := by
      ext j
      simp only [S,T,mem_filter]
      apply and_congr_right
      intro _
      simp only [SignedTerminalWord,NormalizedPhysicalWord,keep.1.1,keep.1.2,keep.2.1,keep.2.2,
        true_and,form,normalized_word_cut_identity,cuts,List.forall_mem_cons]
      omega
    rw [same]
    exact listed_integer_cuts_interval cuts W
  · left
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j member
    obtain ⟨_,nl,nh,_,_,mem,len,_⟩ := (Finset.mem_filter.mp member).2
    exact keep ⟨⟨nl,nh⟩,mem,len⟩

end E138Regularity.Straightening
