module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

namespace E19Twelve
open Finset

variable {V : Type*} [DecidableEq V]

/-- A line crossing every member of a pencil, entirely in their union and
missing the hub, identifies the pencil lines with its points. After the hub
and crossing point are erased, the remaining tips are disjoint, miss the
transversal, and their cardinalities are the line cardinalities minus two. -/
theorem transversal_coordinates (P : Finset (Finset V)) (b : Finset V) (v : V)
    (hub : ∀ e ∈ P, v ∈ e) (off : v ∉ b) (covered : b ⊆ P.biUnion id)
    (linear : ∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).card ≤ 1)
    (one : ∀ e ∈ P, (e ∩ b).card = 1) :
    ∃ h : P ≃ b,
      (∀ e : P, e.val ∩ b = {(h e).val}) ∧
      (∀ e : P, ((e.val.erase v).erase (h e).val).card + 2 = e.val.card) ∧
      (∀ e : P, Disjoint ((e.val.erase v).erase (h e).val) b) ∧
      (∀ e f : P, e ≠ f →
        Disjoint ((e.val.erase v).erase (h e).val) ((f.val.erase v).erase (h f).val)) := by
  classical
  choose cross eq using fun e : P => Finset.card_eq_one.mp (one e.val e.property)
  have both (e : P) : cross e ∈ e.val ∩ b := by
    rw [eq e]
    exact Finset.mem_singleton_self _
  have edge (e : P) := (Finset.mem_inter.mp (both e)).1
  have on (e : P) := (Finset.mem_inter.mp (both e)).2
  have notCenter (e : P) : cross e ≠ v := fun h => off (h ▸ on e)
  let fn (e : P) : b := ⟨cross e, on e⟩
  have inj : Function.Injective fn := by
    intro e f h
    by_contra ne
    have sep : e.val ≠ f.val := fun same => ne (Subtype.ext same)
    have ev : v ∈ e.val ∩ f.val := Finset.mem_inter.mpr ⟨hub _ e.property,hub _ f.property⟩
    have same : cross e = cross f := congrArg Subtype.val h
    have ex : cross e ∈ e.val ∩ f.val := Finset.mem_inter.mpr ⟨edge e,by simpa only [same] using edge f⟩
    exact notCenter e (Finset.card_le_one.mp (linear _ e.property _ f.property sep) _ ex _ ev)
  have surj : Function.Surjective fn := by
    intro x
    obtain ⟨e,he,hx⟩ := Finset.mem_biUnion.mp (covered x.property)
    let z : P := ⟨e,he⟩
    have ex : x.val ∈ z.val ∩ b := Finset.mem_inter.mpr ⟨hx,x.property⟩
    rw [eq z] at ex
    exact ⟨z,Subtype.ext (Finset.mem_singleton.mp ex).symm⟩
  let h := Equiv.ofBijective fn ⟨inj,surj⟩
  refine ⟨h,eq,?_,?_,?_⟩
  · intro e
    have others : cross e ∈ e.val.erase v := Finset.mem_erase.mpr ⟨notCenter e,edge e⟩
    change ((e.val.erase v).erase (cross e)).card + 2 = e.val.card
    have a := Finset.card_erase_add_one others
    have c := Finset.card_erase_add_one (hub _ e.property)
    omega
  · intro e
    apply Finset.disjoint_left.mpr
    intro x hx xb
    obtain ⟨ne,xe⟩ := Finset.mem_erase.mp hx
    have xm : x ∈ e.val ∩ b := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase xe,xb⟩
    rw [eq e] at xm
    exact ne (Finset.mem_singleton.mp xm)
  · intro e f ne
    apply Finset.disjoint_left.mpr
    intro x xe xf
    obtain ⟨notV,ie⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase xe)
    have inf : x ∈ f.val := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase xf)
    have bothX : x ∈ e.val ∩ f.val := Finset.mem_inter.mpr ⟨ie,inf⟩
    have bothV : v ∈ e.val ∩ f.val := Finset.mem_inter.mpr ⟨hub _ e.property,hub _ f.property⟩
    exact notV (Finset.card_le_one.mp (linear _ e.property _ f.property
      (fun same => ne (Subtype.ext same))) _ bothX _ bothV)

#print axioms transversal_coordinates
end E19Twelve
