import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import FleetHelpers.RandomRestriction

namespace FleetHelpers.ResidueCover

open Finset

/-- A colour is unused on the indicated vertex set. -/
def Omitted {I C : Type*} (f : I → C) : Prop := ∃ c : C, ∀ i, f i ≠ c

/-- An r-set is missing if its colour sum equals the construction's offset,
or it does not use every colour. -/
def Bad {V C : Type*} [AddCommGroup C] (χ : V → C) (offset : C) (E : Finset V) : Prop :=
  (∑ x ∈ E, χ x) = offset ∨ Omitted (fun x : E => χ x)

/-- Every (r+1)-set has a missing r-face. When all colours occur, delete a
vertex whose colour is the total sum minus the desired offset. -/
theorem cover {V C : Type*} [DecidableEq V] [AddCommGroup C] (χ : V → C) (offset : C)
    (S : Finset V) {r : ℕ} (size : S.card = r+1) :
    ∃ E ∈ S.powersetCard r, Bad χ offset E := by
  classical
  have face (x : V) (hx : x ∈ S) : S.erase x ∈ S.powersetCard r :=
    mem_powersetCard.mpr ⟨erase_subset _ _,(card_erase_of_mem hx).trans (by omega)⟩
  by_cases full : ∀ c : C, ∃ x ∈ S, χ x = c
  · obtain ⟨x,hx,color⟩ := full ((∑ v ∈ S, χ v)-offset)
    refine ⟨S.erase x,face x hx,Or.inl ?_⟩
    calc
      ∑ v ∈ S.erase x, χ v = (∑ v ∈ S, χ v)-χ x := eq_sub_iff_add_eq.mpr (sum_erase_add S χ hx)
      _ = offset := by rw [color,sub_sub_cancel]
  · push_neg at full
    obtain ⟨c,hc⟩ := full
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨S.erase x,face x hx,Or.inr ⟨c,fun i => hc i (mem_of_mem_erase i.property)⟩⟩

open scoped Classical in
/-- A union bound on colourings missing a colour. Each one-colour
avoidance event has at most (q-1)^r colourings of the r labels. -/
theorem local_omitted_count (I C : Type*) [Fintype I] [Fintype C] :
    (univ.filter (fun f : I → C => Omitted f)).card ≤
      Fintype.card C*(Fintype.card C-1)^Fintype.card I := by
  classical
  let avoid (c : C) : Finset (I → C) :=
    (univ : Finset (I → {x : C // x ≠ c})).image (fun g i => (g i).val)
  have sub : (univ.filter (fun f : I → C => Omitted f)) ⊆ univ.biUnion avoid := by
    intro f hf
    obtain ⟨c,no⟩ := (mem_filter.mp hf).2
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨fun i => ⟨f i,no i⟩,mem_univ _,rfl⟩⟩
  have one (c : C) : (avoid c).card ≤ (Fintype.card C-1)^Fintype.card I := by
    have cardC : Fintype.card {x : C // x ≠ c} = Fintype.card C-1 :=
      (Fintype.card_subtype_compl (fun x : C => x = c)).trans (by rw [Fintype.card_subtype_eq])
    apply card_image_le.trans
    simp only [card_univ,Fintype.card_fun,cardC,le_refl]
  calc
    _ ≤ (univ.biUnion avoid).card := card_le_card sub
    _ ≤ ∑ c : C, (avoid c).card := card_biUnion_le
    _ ≤ ∑ _c : C, (Fintype.card C-1)^Fintype.card I := sum_le_sum fun c _ => one c
    _ = _ := by simp

end FleetHelpers.ResidueCover
