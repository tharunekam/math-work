import ThirteenMaskGeometry
import MatchingLabels

namespace Erdos132.MatchingNormalization

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.ScarceColourCover (Plane)
open Erdos132.OddScarceCore (MatchingOn)
open Erdos132.ThirteenMatchings (Vertex edgeCode fixed)

abbrev Positions := (Fin 4 × Bool) ⊕ Fin 5

/-- The first eight positions are the four consecutive endpoint pairs.
The remaining five positions label the complement of their support. -/
def decode (i : Vertex) : Positions :=
  if h : i.val < 8 then Sum.inl (⟨i.val/2,by omega⟩, i.val%2 == 1)
  else Sum.inr ⟨i.val-8,by have := i.isLt; omega⟩

private theorem decode_inj : Function.Injective decode := by
  have tested : ∀ i j : Vertex, decode i = decode j → i=j := by decide
  exact fun _ _ h => tested _ _ h

private theorem fixed_codes (i j : Vertex) :
    edgeCode (i,j) ∈ fixed ↔ ∃ k : Fin 4,
      (decode i=Sum.inl (k,false) ∧ decode j=Sum.inl (k,true)) ∨
      (decode i=Sum.inl (k,true) ∧ decode j=Sum.inl (k,false)) := by
  have tested : ∀ a b : Vertex, edgeCode (a,b) ∈ fixed ↔ ∃ k : Fin 4,
      (decode a=Sum.inl (k,false) ∧ decode b=Sum.inl (k,true)) ∨
      (decode a=Sum.inl (k,true) ∧ decode b=Sum.inl (k,false)) := by decide
  exact tested i j

/-- Extend a labeling of eight distinct endpoints to all thirteen sites.
The labeling of the four original pairs is retained exactly. -/
theorem extend {A : Finset Plane} (size : A.card=13) (g : (Fin 4 × Bool) ↪ Plane)
    (inside : ∀ p, g p ∈ A) :
    ∃ h : Positions ↪ Plane, (∀ p, h (Sum.inl p)=g p) ∧ ∀ p, h p ∈ A := by
  classical
  let used := univ.map g
  have sub : used ⊆ A := by
    intro x hx
    obtain ⟨p,_,rfl⟩ := mem_map.mp hx
    exact inside p
  have eight : used.card=8 := by simp [used]
  let rest := A \ used
  have partition := card_sdiff_add_card_eq_card sub
  have five : rest.card=5 := by change (A \ used).card=5; omega
  let more : Fin 5 ≃ rest := (Finset.equivFinOfCardEq five).symm
  let h : Positions → Plane := Sum.elim g fun i => (more i).val
  have apart (p : Fin 4 × Bool) (q : Fin 5) : g p ≠ (more q).val := by
    intro eq
    have excluded := (mem_sdiff.mp (more q).property).2
    exact excluded (eq ▸ mem_map.mpr ⟨p,mem_univ _,rfl⟩)
  have inject : Function.Injective h := by
    rintro (p|q) (r|s) same
    · exact congrArg Sum.inl (g.injective same)
    · exact (apart p s same).elim
    · exact (apart r q same.symm).elim
    · exact congrArg Sum.inr (more.injective (Subtype.ext same))
  refine ⟨⟨h,inject⟩,fun _ => rfl,?_⟩
  rintro (p|q)
  · exact inside p
  · exact (mem_sdiff.mp (more q).property).1

/-- Every four-edge geometric matching on thirteen points admits the fixed
bit-mask normalization used by the universal deletion certificate. -/
theorem normalize {A : Finset Plane} {d : ℝ} (size : A.card=13)
    (matching : MatchingOn A d) (mass : pairMultiplicity A d=4) :
    ∃ f : Vertex ↪ Plane, univ.map f=A ∧
      ∀ i j : Vertex, i ≠ j → (dist (f i) (f j)=d ↔ edgeCode (i,j) ∈ fixed) := by
  classical
  obtain ⟨g,inside,_,labels⟩ := Erdos132.MatchingLabels.number_edges matching mass
  obtain ⟨h,old,inA⟩ := extend size g inside
  let f : Vertex ↪ Plane := ⟨fun i => h (decode i),h.injective.comp decode_inj⟩
  have sub : univ.map f ⊆ A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact inA (decode i)
  have same : univ.map f=A := eq_of_subset_of_card_le sub (by simp [size])
  refine ⟨f,same,?_⟩
  intro i j ne
  have interpret (p : Fin 4 × Bool) (k : Vertex) :
      g p=f k ↔ decode k=Sum.inl p := by
    change g p=h (decode k) ↔ _
    rw [← old p,h.injective.eq_iff]
    exact eq_comm
  rw [labels (f i) (inA (decode i)) (f j) (inA (decode j)) (f.injective.ne ne),fixed_codes]
  simp only [interpret]
  constructor
  · rintro ⟨k,hk|hk⟩
    · exact ⟨k,Or.inl hk⟩
    · exact ⟨k,Or.inr ⟨hk.2,hk.1⟩⟩
  · rintro ⟨k,hk|hk⟩
    · exact ⟨k,Or.inl hk⟩
    · exact ⟨k,Or.inr ⟨hk.2,hk.1⟩⟩

end Erdos132.MatchingNormalization
#print axioms Erdos132.MatchingNormalization.extend
#print axioms Erdos132.MatchingNormalization.normalize
