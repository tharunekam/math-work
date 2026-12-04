module

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-! Topology of the patterns that admit a copy in a fixed closed witness. -/

@[expose] public section

open Set

namespace Erdos120.PatternTopology

variable {X P Y ι : Type*} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Y]

/-- The same parameter must place every evaluation of a pattern in the witness. -/
def placed (eval : ι → X × P → Y) (J : Set Y) (K : Set P) : Set X :=
  {x | ∃ p ∈ K, ∀ i, eval i (x, p) ∈ J}

/-- Projection from a compact set of parameters preserves the closed simultaneous constraints. -/
theorem isClosed_placed {eval : ι → X × P → Y} (heval : ∀ i, Continuous (eval i))
    {J : Set Y} (hJ : IsClosed J) {K : Set P} (hK : IsCompact K) :
    IsClosed (placed eval J K) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let lift : X × K → X × P := fun q => (q.1, q.2.1)
  have hlift : Continuous lift := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let S : Set (X × K) := ⋂ i, (eval i ∘ lift) ⁻¹' J
  have hS : IsClosed S := isClosed_iInter fun i => hJ.preimage ((heval i).comp hlift)
  have hproj : Prod.fst '' S = placed eval J K := by
    ext x
    constructor
    · rintro ⟨⟨u, p⟩, hu, rfl⟩
      exact ⟨p.1, p.2, fun i => mem_iInter.mp hu i⟩
    · rintro ⟨p, hp, hall⟩
      exact ⟨(x, ⟨p, hp⟩), mem_iInter.mpr hall, rfl⟩
  rw [← hproj]
  exact isClosedMap_fst_of_compactSpace S hS

/-- Avoiding all parameters in one compact parameter set is an open pattern condition. -/
theorem isOpen_avoiding {eval : ι → X × P → Y} (heval : ∀ i, Continuous (eval i))
    {J : Set Y} (hJ : IsClosed J) {K : Set P} (hK : IsCompact K) :
    IsOpen (placed eval J K)ᶜ :=
  (isClosed_placed heval hJ hK).isOpen_compl

/-- Avoiding every parameter of a countable union of compact boxes is a Gδ condition. -/
theorem isGdelta_avoiding_iUnion {eval : ι → X × P → Y} (heval : ∀ i, Continuous (eval i))
    {J : Set Y} (hJ : IsClosed J) (K : ℕ → Set P) (hK : ∀ n, IsCompact (K n)) :
    IsGδ (placed eval J (⋃ n, K n))ᶜ := by
  have hunion : (placed eval J (⋃ n, K n))ᶜ = ⋂ n, (placed eval J (K n))ᶜ := by
    ext x
    constructor
    · intro hx
      apply mem_iInter.mpr
      rintro n ⟨p, hp, hall⟩
      exact hx ⟨p, mem_iUnion.mpr ⟨n, hp⟩, hall⟩
    · intro hx ⟨p, hp, hall⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      exact (mem_iInter.mp hx n) ⟨p, hn, hall⟩
  rw [hunion]
  exact IsGδ.iInter_of_isOpen fun n => isOpen_avoiding heval hJ (hK n)

end Erdos120.PatternTopology

#print axioms Erdos120.PatternTopology.isClosed_placed
#print axioms Erdos120.PatternTopology.isOpen_avoiding
#print axioms Erdos120.PatternTopology.isGdelta_avoiding_iUnion
