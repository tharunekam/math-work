module
prelude
public import SoftPaletteZero
public import CountCubicTendsto
public import PaletteObstructionUpstream

@[expose] public section
namespace Erdos41.IndividualPaletteUpstream
open Set Filter
open scoped Topology

/-- Actual positive integer counts from a finite list obstruction that
holds uniformly for all subrows below the cutoff. -/
theorem counts_of_subrow (A : Set ℕ)
    (bound : ∀D : ℕ,∃b : ℕ,∀N,b≤N → ∀sites : List ℕ,sites.Nodup →
      (∀x∈sites,x∈A ∧ x≤N) → D*sites.length^3<N) (D : ℕ) :
    ∃b : ℕ,∀N,b≤N → D*(A∩Icc 1 N).ncard^3<N := by
  classical
  obtain ⟨b,late⟩ := bound D
  refine ⟨b,?_⟩
  intro N hN
  have finite : (A∩Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  let s := finite.toFinset
  have valid (x : ℕ) (hx : x∈s.toList) : x∈A ∧ x≤N := by
    have mem : x∈A∩Icc 1 N := finite.mem_toFinset.mp (Finset.mem_toList.mp hx)
    exact ⟨mem.1,mem.2.2⟩
  have h := late N hN s.toList s.nodup_toList valid
  rw [Set.ncard_eq_toFinset_card _ finite]
  simpa only [Finset.length_toList,s] using h

/-- Every fixed collection of prescribed sitewise tests with arbitrarily
large net cubic loss implies convergence of the original counting ratio. -/
theorem tendsto (A : Set ℕ) (B : NtupleCondition A 3)
    (sieve : SoftPaletteZero.ExcludesCritical (fun x => x∈A)) :
    Tendsto (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) := by
  apply CountCubicTendsto.zero
  exact counts_of_subrow A (SoftPaletteZero.eventually_below _
    ((list_B3_iff_upstream (fun x => x∈A)).mpr B) sieve)

/-- The corresponding exact original liminf criterion needs no infinitude
assumption and permits different failed residues on every site. -/
theorem zero (A : Set ℕ) (B : NtupleCondition A 3)
    (sieve : SoftPaletteZero.ExcludesCritical (fun x => x∈A)) :
    atTop.liminf (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))=0 := by
  apply CrossPairCountingDirect.zero_of_all_integer_bounds A
  intro p _ m
  obtain ⟨b,h⟩ := counts_of_subrow A (SoftPaletteZero.eventually_below _
    ((list_B3_iff_upstream (fun x => x∈A)).mpr B) sieve) p
  exact ⟨max m b,Nat.le_max_left _ _,h _ (Nat.le_max_right _ _)⟩

/-- Global covering palettes also give ordinary convergence at the original
real exponent. -/
theorem global_tendsto (A : Set ℕ) (B : NtupleCondition A 3)
    (sieve : PaletteZeroDensity.UnboundedLoss (fun x => x∈A)) :
    Tendsto (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
  CountCubicTendsto.zero _ (PaletteObstructionUpstream.counts A B sieve)

end Erdos41.IndividualPaletteUpstream
#print axioms Erdos41.IndividualPaletteUpstream.counts_of_subrow
#print axioms Erdos41.IndividualPaletteUpstream.tendsto
#print axioms Erdos41.IndividualPaletteUpstream.zero
#print axioms Erdos41.IndividualPaletteUpstream.global_tendsto
