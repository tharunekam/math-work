import NineQuartetCardinality
import IndexedOctalEncoding

namespace Erdos132.NineQuartetCensus

open Finset
open scoped Classical
open Erdos132.ExtensionCensus (Plane)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

def physicalPairs : List (Fin 13 × Fin 13) :=
  [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6),(0,7),(1,7),(2,7),(3,7),(4,7),(5,7),(6,7),(0,8),(1,8),(2,8),(3,8),(4,8),(5,8),(6,8),(7,8),(0,9),(1,9),(2,9),(3,9),(4,9),(5,9),(6,9),(7,9),(8,9),(0,10),(1,10),(2,10),(3,10),(4,10),(5,10),(6,10),(7,10),(8,10),(0,11),(1,11),(2,11),(3,11),(4,11),(5,11),(6,11),(7,11),(8,11),(0,12),(1,12),(2,12),(3,12),(4,12),(5,12),(6,12),(7,12),(8,12),(9,10),(9,11),(9,12),(10,11),(10,12),(11,12)]

def slot (i j k l : Nat) (v : Fin 13) : Nat :=
  if v.val<9 then v.val else if v.val=9 then 9+i else if v.val=10 then 9+j
  else if v.val=11 then 9+k else 9+l

theorem physicalPairs_nodup : physicalPairs.Nodup := by decide +kernel

theorem physicalPairs_set : physicalPairs.toFinset=
    (univ : Finset (Fin 13 × Fin 13)).filter (fun e => e.1<e.2) := by decide +kernel

theorem Table.map_slots (d : Table) (i j k l : Nat) :
    d.edgeList i j k l = physicalPairs.map (fun e => d.pair (slot i j k l e.1) (slot i j k l e.2)) := rfl

private theorem filtered_count {α : Type} [DecidableEq α] (xs : List α) (good : xs.Nodup)
    (test : α → Bool) : xs.countP test=(xs.toFinset.filter fun a => test a=true).card := by
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (good.filter test)]
  congr 1
  ext a
  simp

theorem in_active (d : Table) (i j k l : Nat) {a b : Fin 13} (lt : a<b) :
    d.pair (slot i j k l a) (slot i j k l b)∈d.activeLabels i j k l := by
  apply List.mem_toFinset.mpr
  rw [d.map_slots]
  refine List.mem_map.mpr ⟨(a,b),?_,rfl⟩
  apply List.mem_toFinset.mp
  rw [physicalPairs_set]
  exact mem_filter.mpr ⟨mem_univ _,lt⟩

theorem multiplicity_eq (d : Table) (i j k l : Nat) (f : Fin 13 ↪ Plane) (length : Nat → ℝ)
    (faithful : Set.InjOn length (d.activeLabels i j k l : Set Nat))
    (realized : ∀ a b : Fin 13,a<b → dist (f a) (f b)=length (d.pair (slot i j k l a) (slot i j k l b)))
    {v : Nat} (found : v∈d.activeLabels i j k l) :
    pairMultiplicity (univ.map f) (length v)=(d.edgeList i j k l).count v := by
  classical
  let edge := fun e : Fin 13 × Fin 13 => d.pair (slot i j k l e.1) (slot i j k l e.2)
  have counts : (d.edgeList i j k l).count v =
      ((univ : Finset (Fin 13 × Fin 13)).filter
        (fun e => e.1<e.2 ∧ dist (f e.1) (f e.2)=length v)).card := by
    rw [d.map_slots,List.count_eq_countP,List.countP_map,filtered_count physicalPairs physicalPairs_nodup,
      physicalPairs_set]
    congr 1
    ext e
    simp only [mem_filter,mem_univ,true_and,Function.comp_apply,beq_iff_eq]
    constructor
    · rintro ⟨lt,h⟩
      exact ⟨lt,(realized _ _ lt).trans (congrArg length h)⟩
    · rintro ⟨lt,h⟩
      exact ⟨lt,faithful (in_active d i j k l lt) found ((realized _ _ lt).symm.trans h)⟩
  unfold pairMultiplicity
  rw [Erdos132.ExtensionCensus.twice_upper,counts]
  omega

theorem physical_three (d : Table) {c : Erdos132.IntegralAnchor.Datum}
    {L : List Erdos132.IntegralAnchor.Coeff} (geo : d.geometryChecked c L=true)
    (counts : d.countsChecked=true) (valid : d.checked=true)
    {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (last : l<d.newSites)
    (small : (d.activeLabels i j k l).card≤7)
    (f : Fin 13 ↪ Plane) (length : Nat → ℝ)
    (faithful : Set.InjOn length (d.activeLabels i j k l : Set Nat))
    (realized : ∀ a b : Fin 13,a<b → dist (f a) (f b)=length (d.pair (slot i j k l a) (slot i j k l b))) :
    3≤(rareDistances (univ.map f)).card := by
  classical
  have lower := three_in_edge_list d geo counts valid ij jk kl last small
  have subset : (d.rareLabels i j k l).image length ⊆ rareDistances (univ.map f) := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    have hm := mem_filter.mp hv
    have exactCount := multiplicity_eq d i j k l f length faithful realized hm.1
    have positive := List.count_pos_iff.mpr (List.mem_toFinset.mp hm.1)
    have witness := List.mem_toFinset.mp hm.1
    change v∈d.edgeList i j k l at witness
    rw [d.map_slots] at witness
    obtain ⟨e,he,eq⟩ := List.mem_map.mp witness
    have hsrc := List.mem_toFinset.mpr he
    rw [physicalPairs_set] at hsrc
    have lt := (mem_filter.mp hsrc).2
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨(f e.1,f e.2),mem_offDiag.mpr
      ⟨mem_map.mpr ⟨_,mem_univ _,rfl⟩,mem_map.mpr ⟨_,mem_univ _,rfl⟩,f.injective.ne lt.ne⟩,
      (realized _ _ lt).trans (congrArg length eq)⟩,?_⟩
    change 0<pairMultiplicity (univ.map f) (length v) ∧ pairMultiplicity (univ.map f) (length v)≤(univ.map f).card
    rw [exactCount]
    simpa using And.intro positive hm.2
  have imageSize := card_le_card subset
  have inj : Set.InjOn length (d.rareLabels i j k l : Set Nat) := fun _ h _ g =>
    faithful (mem_filter.mp h).1 (mem_filter.mp g).1
  rw [card_image_of_injOn inj] at imageSize
  exact lower.trans imageSize

end Erdos132.NineQuartetCensus
#print axioms Erdos132.NineQuartetCensus.multiplicity_eq
#print axioms Erdos132.NineQuartetCensus.physical_three
