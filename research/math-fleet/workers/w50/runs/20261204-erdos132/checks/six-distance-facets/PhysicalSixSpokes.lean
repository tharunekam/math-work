import SixPinRuleCore
import DistinctAnchorStars
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum

namespace Erdos132.PhysicalSixSpokes

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.SixPinRules (spoke)

/-- The numeric census reads the six observed hue labels with pin 0
as the least significant digit. -/
def code (f : Fin 6 → Fin 5) : Nat :=
  (f 0).val + 5*((f 1).val + 5*((f 2).val + 5*((f 3).val + 5*((f 4).val + 5*(f 5).val))))

theorem small (f : Fin 6 → Fin 5) : code f<15625 := by
  have h0:=(f 0).isLt
  have h1:=(f 1).isLt
  have h2:=(f 2).isLt
  have h3:=(f 3).isLt
  have h4:=(f 4).isLt
  have h5:=(f 5).isLt
  unfold code
  omega

theorem read (f : Fin 6 → Fin 5) (i : Fin 6) : spoke (code f) i.val=(f i).val := by
  have h0:=(f 0).isLt
  have h1:=(f 1).isLt
  have h2:=(f 2).isLt
  have h3:=(f 3).isLt
  have h4:=(f 4).isLt
  have h5:=(f 5).isLt
  have cases_i : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases cases_i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [spoke, code] <;> omega

theorem injective : Function.Injective code := by
  intro f g eq
  funext i
  apply Fin.ext
  rw [←read f i,←read g i,eq]

theorem sorted_labels {n : Nat} (key : Fin n → Nat) (unique : Function.Injective key) :
    ∃ e : Equiv.Perm (Fin n), StrictMono (key ∘ e) := by
  classical
  let keys := univ.image key
  have size : keys.card=n := by
    rw [show keys = univ.image key from rfl,card_image_of_injective _ unique]
    simp
  let ordered := keys.orderEmbOfFin size
  have lift (i : Fin n) : ∃ j : Fin n,key j=ordered i := by
    have member : ordered i∈keys := keys.orderEmbOfFin_mem size i
    obtain ⟨j,_,eq⟩:=mem_image.mp member
    exact ⟨j,eq⟩
  choose perm matchKey using lift
  have one : Function.Injective perm := by
    intro i j eq
    apply ordered.injective
    rw [←matchKey i,←matchKey j,eq]
  let e := Equiv.ofBijective perm ⟨one,Finite.surjective_of_injective one⟩
  refine ⟨e,?_⟩
  intro i j lt
  change key (perm i)<key (perm j)
  rw [matchKey i,matchKey j]
  exact ordered.strictMono lt

/-- Two targets of the six-pin star map are distinguished in physical space,
so the five distinct extra sites have strictly ordered raw codes after
permuting their names. -/
theorem sorted_targets (H : Finset Plane) (six : H.card=6) (few : (spectrum H).card≤4)
    (pin : Fin 6 → Plane) (covers : ∀p∈H,∃i,pin i=p) (extra : Fin 5 ↪ Plane)
    (label : Fin 5 → Fin 6 → Fin 5) (value : Fin 5 → ℝ)
    (measured : ∀ j i,dist (pin i) (extra j)=value (label j i)) :
    ∃ e : Equiv.Perm (Fin 5),StrictMono (fun i=>code (label (e i))) := by
  apply sorted_labels (fun i=>code (label i))
  intro j k eq
  have same := injective eq
  apply extra.injective
  apply Erdos132.DistinctAnchorStars.identifies H (by omega)
  intro p hp
  obtain ⟨i,rfl⟩:=covers p hp
  rw [measured j i,measured k i,congrFun same i]

end Erdos132.PhysicalSixSpokes
#print axioms Erdos132.PhysicalSixSpokes.small
#print axioms Erdos132.PhysicalSixSpokes.read
#print axioms Erdos132.PhysicalSixSpokes.injective
#print axioms Erdos132.PhysicalSixSpokes.sorted_labels
#print axioms Erdos132.PhysicalSixSpokes.sorted_targets
