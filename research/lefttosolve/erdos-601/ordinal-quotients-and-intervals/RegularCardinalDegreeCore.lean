import CardinalRemainderClassification
import DisjointChromaticObstructions

/-! # Degree cores at regular cardinal thresholds -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 Set SimpleGraph
open scoped Cardinal

/-- At a regular threshold with positive terminal remainder, every full
suborder of a rayless counterexample has a vertex of internal degree at least κ. -/
theorem large_internal_degree_of_positive_remainder {V : Type} [LinearOrder V] [WellFoundedLT V]
    {κ : Cardinal.{0}} (reg : κ.IsRegular) {α : Ordinal.{0}}
    (tail : HasPathOrIndepSetOfType (α % κ.ord)) (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (absent : α ∉ independentSpectrum G) (S : Set V) (full : typeLT S = α) :
    ∃ x : S, κ ≤ #((G.induce S).neighborSet x) := by
  classical
  by_contra! small
  have good := (small_neighborhood_partition_iff_remainder reg.aleph0_le α).mpr tail
  rcases small_neighborhood_partition_on_model full good (G.induce S)
      (smallNeighborhoodUnions_of_regular reg _ small) with ray | copy
  · exact (rayless_comap G rayless Subtype.val Subtype.val_injective) ray
  · exact absent (spectrum_comap_subset G (Subtype.val : S → V) (fun _ _ h => h) copy)

/-- Raising the degree threshold to any regular κ with positive
remainder still leaves the entire principal order type. -/
theorem regular_large_degree_vertices_full {V : Type} [LinearOrder V] [WellFoundedLT V]
    {κ : Cardinal.{0}} (reg : κ.IsRegular) (η : Ordinal.{0})
    (tail : HasPathOrIndepSetOfType ((ω ^ η) % κ.ord)) (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (size : typeLT V = ω ^ η) (absent : ω ^ η ∉ independentSpectrum G) :
    typeLT ({x : V | κ ≤ #(G.neighborSet x)} : Set V) = ω ^ η := by
  classical
  let low := ({x : V | #(G.neighborSet x) < κ} : Set V)
  have lowSize : typeLT low < ω ^ η := by
    apply lt_of_le_of_ne ((Ordinal.type_set_le low).trans_eq size)
    intro eq
    obtain ⟨x, large⟩ := large_internal_degree_of_positive_remainder reg tail G rayless absent low eq
    let emb : (G.induce low).neighborSet x ↪ G.neighborSet x.val :=
      ⟨fun y => ⟨y.val.val,y.property⟩, fun _ _ same => Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet x.val => z.val) same))⟩
    exact x.property.not_ge (large.trans (Cardinal.mk_le_of_injective emb.injective))
  have univSize : typeLT (Set.univ : Set V) = ω ^ η := OMA.Erdos601EHM.typeLT_univ.trans size
  have largeSize := OMA.Erdos601EHM.typeLT_sdiff_of_lt_omega0_opow univSize lowSize
  have eq : (Set.univ : Set V) \ low = {x : V | κ ≤ #(G.neighborSet x)} := by
    ext x
    simp [low]
  rw [← eq]
  exact largeSize

/-- Recompute all degrees inside the retained vertices before pruning again. -/
def cardinalDegreeStep {V : Type} (κ : Cardinal.{0}) (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | v ∈ S ∧ κ ≤ #(G.neighborSet v ∩ S : Set V)}

theorem induced_neighbor_intersection_card {V : Type} (G : SimpleGraph V) (S : Set V) (x : S) :
    #((G.induce S).neighborSet x) = #(G.neighborSet x.val ∩ S : Set V) := by
  apply Cardinal.mk_congr
  exact ⟨fun y => ⟨y.val.val,y.property,y.val.property⟩,
    fun y => ⟨⟨y.val,y.property.2⟩,y.property.1⟩,fun _ => rfl,fun _ => rfl⟩

theorem cardinalDegreeStep_full {V : Type} [LinearOrder V] [WellFoundedLT V]
    {κ : Cardinal.{0}} (reg : κ.IsRegular) (η : Ordinal.{0})
    (tail : HasPathOrIndepSetOfType ((ω ^ η) % κ.ord)) (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (absent : ω ^ η ∉ independentSpectrum G) (S : Set V) (full : typeLT S = ω ^ η) :
    typeLT (cardinalDegreeStep κ G S) = ω ^ η := by
  let H := ({x : S | κ ≤ #((G.induce S).neighborSet x)} : Set S)
  have eq : cardinalDegreeStep κ G S = (Subtype.val : S → V) '' H := by
    ext v
    constructor
    · rintro ⟨inside,many⟩
      exact ⟨⟨v,inside⟩, many.trans_eq (induced_neighbor_intersection_card G S ⟨v,inside⟩).symm,rfl⟩
    · rintro ⟨x,many,rfl⟩
      exact ⟨x.property, (show κ ≤ #((G.induce S).neighborSet x) from many).trans_eq (induced_neighbor_intersection_card G S x)⟩
  rw [eq, OMA.Erdos601EHM.typeLT_image_strictMono (show StrictMono (Subtype.val : S → V) from fun _ _ h => h)]
  apply regular_large_degree_vertices_full reg η tail (G.induce S)
    (rayless_comap G rayless Subtype.val Subtype.val_injective) full
  exact fun mem => absent (spectrum_comap_subset G (Subtype.val : S → V) (fun _ _ h => h) mem)

def cardinalDegreeLayers {V : Type} (κ : Cardinal.{0}) (G : SimpleGraph V) : ℕ → Set V
  | 0 => Set.univ
  | n+1 => cardinalDegreeStep κ G (cardinalDegreeLayers κ G n)

theorem cardinalDegreeLayers_full {V : Type} [LinearOrder V] [WellFoundedLT V]
    {κ : Cardinal.{0}} (reg : κ.IsRegular) (η : Ordinal.{0})
    (tail : HasPathOrIndepSetOfType ((ω ^ η) % κ.ord)) (G : SimpleGraph V) (rayless : ¬ HasRay G)
    (size : typeLT V = ω ^ η) (absent : ω ^ η ∉ independentSpectrum G) (n : ℕ) :
    typeLT (cardinalDegreeLayers κ G n) = ω ^ η := by
  induction n with
  | zero => exact OMA.Erdos601EHM.typeLT_univ.trans size
  | succ n ih => exact cardinalDegreeStep_full reg η tail G rayless absent _ ih

theorem fresh_neighbor_in_cardinal_layer {V : Type} {κ : Cardinal.{0}} (G : SimpleGraph V)
    (n : ℕ) {x : V} (live : x ∈ cardinalDegreeLayers κ G (n+1)) (F : Set V) (small : #F < κ) :
    ∃ y ∈ cardinalDegreeLayers κ G n, G.Adj x y ∧ y ∉ F := by
  have large : κ ≤ #(G.neighborSet x ∩ cardinalDegreeLayers κ G n : Set V) := live.2
  obtain ⟨y,⟨edge,inside⟩,fresh⟩ := Set.not_subset.mp
    (fun sub => small.not_ge (large.trans (Cardinal.mk_le_mk_of_subset sub)))
  exact ⟨y,inside,edge,fresh⟩

end OrdinalRay

#print axioms OrdinalRay.large_internal_degree_of_positive_remainder
#print axioms OrdinalRay.regular_large_degree_vertices_full
#print axioms OrdinalRay.cardinalDegreeStep
#print axioms OrdinalRay.induced_neighbor_intersection_card
#print axioms OrdinalRay.cardinalDegreeStep_full
#print axioms OrdinalRay.cardinalDegreeLayers
#print axioms OrdinalRay.cardinalDegreeLayers_full
#print axioms OrdinalRay.fresh_neighbor_in_cardinal_layer
