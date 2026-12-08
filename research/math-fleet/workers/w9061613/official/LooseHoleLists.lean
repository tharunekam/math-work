import PhysicalDiagonalCharge
namespace PentominoPhysicalZones
open PentominoShallowDiagonal

theorem extend_once {H : Finset Cell} {L : List Cell} (clean : L.Nodup) (sub : L.toFinset⊆H)
    (short : L.length<H.card) :
    ∃ p : Cell,(p::L).Nodup ∧ (p::L).toFinset⊆H := by
  have c : L.toFinset.card=L.length := by rw [List.card_toFinset,clean.dedup]
  have rest : 0<(H\L.toFinset).card := by rw [Finset.card_sdiff_of_subset sub,c]; omega
  obtain ⟨p,hp⟩ := Finset.card_pos.mp rest
  obtain ⟨inside,out⟩ := Finset.mem_sdiff.mp hp
  refine ⟨p,List.nodup_cons.mpr ⟨by simpa using out,clean⟩,?_⟩
  intro x hx
  have options : x=p ∨ x∈L := by simpa using hx
  rcases options with rfl|h
  · exact inside
  · exact sub (by simpa using h)

theorem complete_one {H : Finset Cell} {L : List Cell} (clean : L.Nodup) (sub : L.toFinset⊆H)
    (len : H.card=L.length+1) : ∃ p : Cell,(p::L).Nodup ∧ (p::L).toFinset=H := by
  obtain ⟨p,new,ss⟩ := extend_once clean sub (by omega)
  refine ⟨p,new,Finset.eq_of_subset_of_card_le ss ?_⟩
  rw [List.card_toFinset,new.dedup,len]
  simp

theorem complete_two {H : Finset Cell} {L : List Cell} (clean : L.Nodup) (sub : L.toFinset⊆H)
    (len : H.card=L.length+2) : ∃ p q : Cell,(p::q::L).Nodup ∧ (p::q::L).toFinset=H := by
  obtain ⟨q,new,ss⟩ := extend_once clean sub (by omega)
  obtain ⟨p,done,eq⟩ := complete_one new ss (by simp [len,Nat.add_assoc])
  exact ⟨p,q,done,eq⟩

end PentominoPhysicalZones
#print axioms PentominoPhysicalZones.complete_one
#print axioms PentominoPhysicalZones.complete_two
