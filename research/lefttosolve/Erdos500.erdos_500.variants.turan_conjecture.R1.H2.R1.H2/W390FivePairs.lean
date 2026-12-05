import W390SharpLink

/-! An eight-vertex clean hypergraph realizing five of the six pair traces. -/

namespace W390FivePairs

open W390SharpLink (Vertex Graph triple edgeCount linkTrace)

def graph : Graph :=
  {triple 0 1 2, triple 0 1 3, triple 0 1 5, triple 0 1 6, triple 0 2 3,
   triple 0 2 5, triple 0 2 7, triple 0 3 4, triple 0 4 6, triple 0 4 7,
   triple 0 5 6, triple 0 5 7, triple 1 2 4, triple 1 3 4, triple 1 3 6,
   triple 1 3 7, triple 1 4 5, triple 1 4 6, triple 1 4 7, triple 1 6 7,
   triple 2 3 6, triple 2 3 7, triple 2 4 5, triple 2 4 6, triple 2 4 7,
   triple 2 6 7, triple 3 4 5, triple 3 5 6, triple 3 5 7, triple 4 5 6,
   triple 5 6 7}

def columns : Finset Vertex := {1, 2, 3, 4}

def omitted : Finset Vertex := {3, 4}

def pairTraces : Finset (Finset Vertex) :=
  ((Finset.univ : Finset Vertex).image (fun r => linkTrace graph 0 r columns)).filter
    (fun t => t.card = 2)

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

theorem uniform : graph ⊆ (Finset.univ : Finset Vertex).powersetCard 3 := by decide +kernel

theorem clean (S : Finset Vertex) (hS : S.card = 4) :
    edgeCount graph S = 0 ∨ edgeCount graph S = 2 ∨ edgeCount graph S = 3 := by
  have table : ∀ T ∈ (Finset.univ : Finset Vertex).powersetCard 4,
      edgeCount graph T = 0 ∨ edgeCount graph T = 2 ∨ edgeCount graph T = 3 := by decide +kernel
  exact table S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩)

theorem pair_table : pairTraces = (columns.powersetCard 2).erase omitted := by decide +kernel

theorem realizes_iff {T : Finset Vertex} (hT : T ⊆ columns) (hsize : T.card = 2) :
    (∃ r : Vertex, linkTrace graph 0 r columns = T) ↔ T ≠ omitted := by
  have hp : T ∈ columns.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hT, hsize⟩
  constructor
  · rintro ⟨r, rfl⟩
    have hm : linkTrace graph 0 r columns ∈ pairTraces :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ r), hsize⟩
    rw [pair_table] at hm
    exact (Finset.mem_erase.mp hm).1
  · intro hne
    have hm : T ∈ pairTraces := by
      rw [pair_table]
      exact Finset.mem_erase.mpr ⟨hne, hp⟩
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
    exact ⟨r, hr⟩

end W390FivePairs
