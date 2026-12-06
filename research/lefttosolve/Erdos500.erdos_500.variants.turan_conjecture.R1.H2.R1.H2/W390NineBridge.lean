import W390NineLabels
import W390NineCertificateData

/-! Transport the indexed edit certificates to uniform graphs on the nine witness vertices. -/

namespace W390NineBridge

open W390AnchoredWitness W390WeightedBoundary W390NineCertificate W390NineLabels

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private theorem face_binding : ∀ q : Quartet,
    (faces q).image vertexTriple = (vertexQuartet q).powersetCard 3 := by decide +kernel

private theorem label_binding : ∀ i : Face,
    (i ∈ original ↔ vertexTriple i ∈ witness) ∧
    baseWeight i = boundaryWeight (vertexTriple i) ∧
    heavyCount i = (vertexTriple i ∩ heavy).card := by decide +kernel

def edits (H : Graph) : Graph := (witness \ H) ∪ (H \ witness)

/-- The coordinates of the actual symmetric difference. -/
def flipIndices (H : Graph) : Finset Face :=
  Finset.univ.filter (fun i => vertexTriple i ∈ edits H)

private theorem mem_flip (H : Graph) (i : Face) :
    i ∈ flipIndices H ↔ vertexTriple i ∈ edits H := by simp [flipIndices]

private theorem edits_uniform (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) :
    edits H ⊆ Finset.univ.powersetCard 3 := by
  intro t ht
  rcases Finset.mem_union.mp ht with hw | hh
  · exact witness_uniform (Finset.mem_sdiff.mp hw).1
  · exact hH (Finset.mem_sdiff.mp hh).1

theorem flip_image (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) :
    (flipIndices H).image vertexTriple = edits H := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact (mem_flip H i).mp hi
  · intro ht
    have mem := edits_uniform H hH ht
    rw [← vertexTriple_range] at mem
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_image.mpr ⟨i, (mem_flip H i).mpr ht, rfl⟩

private theorem mem_present (H : Graph) (q : Quartet) (i : Face) :
    i ∈ W390FlipClauses.present original (flipIndices H) (faces q) ↔
      i ∈ faces q ∧ vertexTriple i ∈ H := by
  simp only [W390FlipClauses.present, Finset.mem_filter, mem_flip, (label_binding i).1,
    edits, Finset.mem_union, Finset.mem_sdiff]
  tauto

private theorem present_image (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) (q : Quartet) :
    (W390FlipClauses.present original (flipIndices H) (faces q)).image vertexTriple =
      H.hypergraphInduce (vertexQuartet q) := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨face, edge⟩ := (mem_present H q i).mp hi
    have mem : vertexTriple i ∈ (faces q).image vertexTriple :=
      Finset.mem_image.mpr ⟨i, face, rfl⟩
    rw [face_binding q] at mem
    exact Finset.mem_filter.mpr ⟨edge, (Finset.mem_powersetCard.mp mem).1⟩
  · intro ht
    obtain ⟨edge, sub⟩ := Finset.mem_filter.mp ht
    have mem : t ∈ (vertexQuartet q).powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨sub, (Finset.mem_powersetCard.mp (hH edge)).2⟩
    rw [← face_binding q] at mem
    obtain ⟨i, face, rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_image.mpr ⟨i, (mem_present H q i).mpr ⟨face, edge⟩, rfl⟩

theorem feasible (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) (hc : W390Structure.Clean H) :
    Feasible (flipIndices H) := by
  intro q
  have imageCard := congrArg Finset.card (present_image H hH q)
  rw [Finset.card_image_of_injective _ vertexTriple_injective] at imageCard
  have clean := (W390Clone.cleanOn_univ_iff H hH).2 hc
  unfold W390FlipClauses.legal
  rw [imageCard]
  exact clean _ (Finset.subset_univ _) (vertexQuartet_card q)

private def actualPrice (d a b c : ℕ) (t : Finset Vertex) : ℕ :=
  boundaryWeight t * match (t ∩ heavy).card with
    | 0 => c
    | 1 => b
    | 2 => a
    | _ => d

private theorem price_binding (d a b c : ℕ) (i : Face) :
    price d a b c i = actualPrice d a b c (vertexTriple i) := by
  simp only [price, actualPrice, (label_binding i).2.1, (label_binding i).2.2]
  generalize (vertexTriple i ∩ heavy).card = k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k => cases k <;> rfl

/-- Numbering the flips preserves every linear combination of their four layer weights. -/
theorem weight_layers (d a b c : ℕ) (H : Graph) (hH : H ⊆ Finset.univ.powersetCard 3) :
    W390FlipClauses.weight (price d a b c) (flipIndices H) =
      layerCost H 3*d + layerCost H 2*a + layerCost H 1*b + layerCost H 0*c := by
  have sum_edits : W390FlipClauses.weight (price d a b c) (flipIndices H) =
      ∑ t ∈ edits H, actualPrice d a b c t := by
    rw [← flip_image H hH, Finset.sum_image vertexTriple_injective.injOn]
    exact Finset.sum_congr rfl (fun i _ => price_binding d a b c i)
  rw [sum_edits]
  unfold layerCost layerEdits
  simp only [Finset.sum_filter, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have ht3 := (Finset.mem_powersetCard.mp (edits_uniform H hH ht)).2
  have bound := Finset.card_inter_add_card_sdiff t heavy
  have count : (t ∩ heavy).card = 0 ∨ (t ∩ heavy).card = 1 ∨
      (t ∩ heavy).card = 2 ∨ (t ∩ heavy).card = 3 := by omega
  rcases count with k | k | k | k <;> simp [actualPrice, k]

end W390NineBridge
