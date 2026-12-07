import IntegralAnchorCover
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

namespace Erdos132.IntegralAnchor

open Finset

/-- If a physical length is among the old lengths or the permitted fresh
spectrum, the corresponding coefficient lies in an old slot or in a set of
cardinality at most that of the fresh spectrum. -/
theorem profile_of_embedded_spokes {α : Type*} [DecidableEq α] {d : Datum} {p : Point}
    (enc : Coeff ↪ α) (cover : d.coversPoint p=true) (outside : p∉d.sites)
    (fresh : Finset α) (room : fresh.card≤7-d.lengths.length)
    (labels : ∀ q∈d.sites, enc (distance d p q) ∈ d.lengths.toFinset.map enc ∨
      enc (distance d p q) ∈ fresh) : ∃ r∈d.profiles,r.point=p := by
  classical
  let V := (d.sites.map (distance d p)).toFinset \ d.lengths.toFinset
  have covered : V.map enc ⊆ fresh := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨realized,new⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp realized)
    rcases labels q hq with old | good
    · obtain ⟨a,ha,same⟩ := Finset.mem_map.mp old
      exact (new ((enc.injective same) ▸ ha)).elim
    · exact good
  have card := Finset.card_le_card covered
  have bound : V.card≤7-d.lengths.length := by
    rw [Finset.card_map] at card
    exact card.trans room
  apply profile_of_cover cover outside V.toList (by simpa using bound)
  intro q hq old
  apply Finset.mem_toList.mpr
  apply Finset.mem_sdiff.mpr
  exact ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩),
    fun h => old (List.mem_toFinset.mp h)⟩

end Erdos132.IntegralAnchor
#print axioms Erdos132.IntegralAnchor.profile_of_embedded_spokes
