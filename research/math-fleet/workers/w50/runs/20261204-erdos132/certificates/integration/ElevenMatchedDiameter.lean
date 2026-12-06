import ElevenDeletion
import SaturatedTenEndpoints
import DiametralSites

namespace Erdos132.ElevenMatchedDiameter

open Finset Erdos132.PlanarGram Erdos132.NineTenReduction
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- A five-edge matching cannot be the diameter graph of an eleven-site
counterexample. The ten covered endpoints have the same second moment, so
the isolated site would have to be their common circle centre. -/
theorem two_rare (A : Finset Plane) (size : A.card=11) (D : ℝ) (hD : D∈spectrum A)
    (maximum : ∀ d∈spectrum A, d≤D) (q : Plane) (hq : q∈A)
    (isolated : ∀ x∈A.erase q, dist x q≠D)
    (matching : ∀ a∈A.erase q, SaturatedTenEndpoints.degree (A.erase q) a D=1) :
    2≤(rareDistances A).card := by
  classical
  by_contra! small
  obtain ⟨E,hE,big,five,only,_,_,_⟩ := ElevenDeletion.necessary A size (by omega)
  have ed : E=D := le_antisymm (maximum _ hE) (big _ hD)
  subst E
  let B := A.erase q
  let P := (spectrum A).erase D
  have ten : B.card=10 := by simp [B,card_erase_of_mem hq,size]
  have four : P.card=4 := by simp [P,card_erase_of_mem hD,five]
  have remove : insert q B=A := insert_erase hq
  have sub : B⊆A := erase_subset q A
  have realized {x y : Plane} (hx : x∈A) (hy : y∈A) (ne : x≠y) : dist x y∈spectrum A :=
    mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,ne⟩,rfl⟩
  have positive {d : ℝ} (hd : d∈spectrum A) : 0<d := by
    obtain ⟨⟨x,y⟩,pair,edge⟩ := mem_image.mp hd
    change dist x y=d at edge
    exact edge ▸ dist_pos.mpr (mem_offDiag.mp pair).2.2
  have upper (x : Plane) (hx : x∈B) (y : Plane) (hy : y∈B) : dist x y≤D := by
    by_cases eq : x=y
    · simpa only [eq,dist_self] using (positive hD).le
    · exact maximum _ (realized (sub hx) (sub hy) eq)
  have covered (x : Plane) (hx : x∈B) : ∃ y∈B, dist x y=D := by
    have pos : 0<SaturatedTenEndpoints.degree B x D := by rw [matching x hx]; decide
    obtain ⟨y,hy⟩ := card_pos.mp pos
    obtain ⟨hy,distY⟩ := mem_filter.mp hy
    exact ⟨y,(mem_erase.mp hy).2,(dist_comm x y).trans distY⟩
  apply SaturatedTenEndpoints.excluded B ten D P four (notMem_erase _ _) ?_ matching ?_ q ?_ ?_
  · intro a ha x hx
    have h := realized (sub (mem_erase.mp hx).2) (sub ha) (mem_erase.mp hx).1
    simpa only [P,insert_erase hD] using h
  · intro a ha d hd
    obtain ⟨diff,mem⟩ := mem_erase.mp hd
    have cap := DiametralSites.short_degree (positive mem) (lt_of_le_of_ne (maximum _ mem) diff)
      upper covered ha
    apply (card_le_card (t:=B.filter (fun b=>dist a b=d)) ?_).trans cap
    intro y hy
    obtain ⟨yb,distance⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨(mem_erase.mp yb).2,(dist_comm a y).trans distance⟩
  · intro x hx
    exact mem_erase.mpr ⟨isolated x hx,realized (sub hx) hq (mem_erase.mp hx).1⟩
  · intro d hd
    rw [remove]
    obtain ⟨diff,mem⟩ := mem_erase.mp hd
    by_contra! low
    have rare : d∈rareDistances A := mem_filter.mpr ⟨mem,CollinearRare.realized_pos mem,by omega⟩
    exact diff (by simpa [only] using rare)

end Erdos132.ElevenMatchedDiameter
#print axioms Erdos132.ElevenMatchedDiameter.two_rare
