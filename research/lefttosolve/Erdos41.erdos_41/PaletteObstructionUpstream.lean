module
prelude
public import PaletteZeroDensity
public import CrossPairCountingDirect

@[expose] public section
namespace Erdos41.PaletteObstructionUpstream
open Set Filter

/-- The finite arithmetic obstruction bounds the actual counting cube at
all sufficiently large physical cutoffs, for every positive cubic price. -/
theorem counts (A : Set ℕ) (B : NtupleCondition A 3)
    (loss : PaletteZeroDensity.UnboundedLoss (fun x => x∈A)) (D : ℕ) :
    ∃b : ℕ, ∀N, b≤N → D*(A∩Icc 1 N).ncard^3<N := by
  classical
  have listB := (list_B3_iff_upstream (fun x => x∈A)).mpr B
  obtain ⟨b,late⟩ := PaletteZeroDensity.eventually_below _ listB loss D
  refine ⟨b,?_⟩
  intro N hN
  have finite : (A∩Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  let s := finite.toFinset
  have valid (x : ℕ) (hx : x∈s.toList) : x∈A ∧ x≤N := by
    have mem : x∈A∩Icc 1 N := finite.mem_toFinset.mp (Finset.mem_toList.mp hx)
    exact ⟨mem.1,mem.2.2⟩
  have bound := late N hN s.toList s.nodup_toList valid
  rw [Set.ncard_eq_toFinset_card _ finite]
  simpa only [Finset.length_toList,s] using bound

/-- Original Erdős 41 counting liminf under unbounded residue loss. -/
theorem zero (A : Set ℕ) (B : NtupleCondition A 3)
    (loss : PaletteZeroDensity.UnboundedLoss (fun x => x∈A)) :
    atTop.liminf (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 := by
  apply CrossPairCountingDirect.zero_of_all_integer_bounds A
  intro p _ n
  obtain ⟨b,bound⟩ := counts A B loss p
  exact ⟨max n b,Nat.le_max_left _ _,bound _ (Nat.le_max_right _ _)⟩

end Erdos41.PaletteObstructionUpstream
#print axioms Erdos41.PaletteObstructionUpstream.counts
#print axioms Erdos41.PaletteObstructionUpstream.zero
