import FleetHelpers.SixRegisteredRows
import FleetHelpers.RegisteredLinkDefs

/-! Every extremal tetrahedron-free system on six vertices is a relabeling of one fixed system. -/

namespace FleetHelpers.SixRegistered

open Finset FleetHelpers.SixOrbit FleetHelpers.SixRegisteredRows
open FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks FleetHelpers.LinkCertificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private def inverseLabel (p : List Nat) (i : Fin 6) : Fin 6 := Fin.ofNat 6 (p.idxOf i.val)

private def Accepted (t : Nat × List Nat) : Prop :=
  Function.Bijective (inverseLabel t.2) ∧
    FleetHelpers.MaskFamilies.relabel (inverseLabel t.2) (family 6 t.1) = family 6 261091

private instance (t : Nat × List Nat) : Decidable (Accepted t) := by
  unfold Accepted
  infer_instance

private theorem row0 : Accepted (261091, [0,1,2,3,4,5]) := by decide +kernel
private theorem row1 : Accepted (391125, [0,1,2,4,3,5]) := by decide +kernel
private theorem row2 : Accepted (454585, [0,1,2,5,3,4]) := by decide +kernel
private theorem row3 : Accepted (490397, [0,2,1,3,4,5]) := by decide +kernel
private theorem row4 : Accepted (505771, [0,2,1,4,3,5]) := by decide +kernel
private theorem row5 : Accepted (511943, [0,2,1,5,3,4]) := by decide +kernel
private theorem row6 : Accepted (517613, [0,3,4,5,1,2]) := by decide +kernel
private theorem row7 : Accepted (518875, [0,4,3,5,1,2]) := by decide +kernel
private theorem row8 : Accepted (521015, [0,5,3,4,1,2]) := by decide +kernel
private theorem row9 : Accepted (647030, [0,1,3,4,2,5]) := by decide +kernel
private theorem row10 : Accepted (704250, [0,1,3,5,2,4]) := by decide +kernel
private theorem row11 : Accepted (752254, [0,3,1,2,4,5]) := by decide +kernel
private theorem row12 : Accepted (761326, [0,2,4,5,1,3]) := by decide +kernel
private theorem row13 : Accepted (767847, [0,3,1,5,2,4]) := by decide +kernel
private theorem row14 : Accepted (768827, [0,4,2,5,1,3]) := by decide +kernel
private theorem row15 : Accepted (773867, [0,3,1,4,2,5]) := by decide +kernel
private theorem row16 : Accepted (776919, [0,5,2,4,1,3]) := by decide +kernel
private theorem row17 : Accepted (818684, [0,1,4,5,2,3]) := by decide +kernel
private theorem row18 : Accepted (876254, [0,2,3,5,1,4]) := by decide +kernel
private theorem row19 : Accepted (882493, [0,3,2,5,1,4]) := by decide +kernel
private theorem row20 : Accepted (883543, [0,4,1,5,2,3]) := by decide +kernel
private theorem row21 : Accepted (898430, [0,4,1,2,3,5]) := by decide +kernel
private theorem row22 : Accepted (904669, [0,4,1,3,2,5]) := by decide +kernel
private theorem row23 : Accepted (906727, [0,5,2,3,1,4]) := by decide +kernel
private theorem row24 : Accepted (933694, [0,2,3,4,1,5]) := by decide +kernel
private theorem row25 : Accepted (945885, [0,3,2,4,1,5]) := by decide +kernel
private theorem row26 : Accepted (948923, [0,5,1,4,2,3]) := by decide +kernel
private theorem row27 : Accepted (962027, [0,4,2,3,1,5]) := by decide +kernel
private theorem row28 : Accepted (964029, [0,5,1,3,2,4]) := by decide +kernel
private theorem row29 : Accepted (969982, [0,5,1,2,3,4]) := by decide +kernel

private theorem labels {t : Nat × List Nat} (ht : t ∈ witnesses) : Accepted t := by
  simp only [witnesses, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28
  · exact row29

private theorem registry :
    (tripleRows 6).length = 20 ∧ (tripleRows 6).toFinset = (univ : Finset (Fin 6)).powersetCard 3 ∧
    ∀ i : Fin 20, (tripleRows 6)[i.val]? = some (triple i) := by decide +kernel

private theorem registered_family_of_bits (H : Finset (Finset (Fin 6))) (hu : H.IsUniform 3)
    (m : Nat) (bits : ∀ i : Fin 20, m.testBit i.val = decide (triple i ∈ H)) :
    family 6 m = H := by
  let l := tripleRows 6
  have sub : H ⊆ l.toFinset := by
    intro e he
    change e ∈ (tripleRows 6).toFinset
    rw [registry.2.1]
    exact mem_powersetCard.mpr ⟨subset_univ _,hu e he⟩
  have eq : present l.length m = present l.length (encode l (fun e => decide (e ∈ H))) := by
    unfold present
    apply List.filter_congr
    intro i hi
    have il := List.mem_range.mp hi
    have hi20 : i < 20 := il.trans_le registry.1.le
    let j : Fin 20 := ⟨i,hi20⟩
    have hlookup : l[i]? = some (triple j) := registry.2.2 j
    have hval := (List.getElem?_eq_getElem il).symm.trans hlookup
    rw [encode_at _ _ _ il]
    exact (bits j).trans (congrArg (fun e : Finset (Fin 6) => decide (e ∈ H)) (Option.some.inj hval).symm)
  change selected ∅ l m = H
  calc
    selected ∅ l m = selected ∅ l (encode l (fun e => decide (e ∈ H))) := by
      unfold selected
      rw [eq]
    _ = H := selected_encode ∅ l H sub

theorem classify_six (H : Finset (Finset (Fin 6))) (hu : H.IsUniform 3)
    (hf : ¬ H.ContainsCompleteHypergraph 3 4) (size : H.card = 14) :
    ∃ π : Equiv.Perm (Fin 6), FleetHelpers.MaskFamilies.relabel π H =
      FleetHelpers.RegisteredLinks.family 6 261091 := by
  obtain ⟨m, hm, bits⟩ := mask_spec H hu hf size
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  obtain ⟨bij, eq⟩ := labels ht
  exact ⟨Equiv.ofBijective _ bij, registered_family_of_bits H hu _ bits ▸ eq⟩

end FleetHelpers.SixRegistered
