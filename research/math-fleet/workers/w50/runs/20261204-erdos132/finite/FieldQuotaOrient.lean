import FieldQuotaPhysicalPairs
import Mathlib.Data.List.Nodup

namespace Erdos132.FieldQuota
open Finset
open Erdos132.PlanarGram (Plane)

/-- A chosen numbering or rank orients each physical edge once. -/
noncomputable def oriented (A : Finset Plane) (key : Plane → Nat) : List (Plane × Plane) :=
  (A.offDiag.filter (fun e => key e.1<key e.2)).toList

theorem orientations_complete (A : Finset Plane) (key : Plane → Nat)
    (injects : Set.InjOn key (A : Set Plane)) :
    ((oriented A key)++(oriented A key).map Prod.swap).Perm A.offDiag.toList := by
  classical
  let L := oriented A key
  have forward (e : Plane × Plane) : e∈L ↔ e∈A.offDiag ∧ key e.1<key e.2 := by
    simp [L,oriented]
  have back (e : Plane × Plane) : e∈L.map Prod.swap ↔ e.swap∈L := by
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      simpa using hz
    · intro h
      exact List.mem_map.mpr ⟨e.swap,h,by simp⟩
  have nd : L.Nodup := by simp [L,oriented]
  have swapInj : Function.Injective (Prod.swap : Plane × Plane → Plane × Plane) := by
    intro u v eq
    simpa using congrArg Prod.swap eq
  have sep : L.Disjoint (L.map Prod.swap) := by
    intro e he hs
    exact (not_lt_of_ge ((forward e).mp he).2.le) ((forward e.swap).mp ((back e).mp hs)).2
  have both := nd.append (List.Nodup.map swapInj nd) sep
  apply (List.perm_ext_iff_of_nodup both (by simp)).2
  rintro ⟨a,b⟩
  simp only [List.mem_append,back,forward,Finset.mem_toList,Finset.mem_offDiag,
    Prod.fst_swap,Prod.snd_swap]
  constructor
  · rintro ⟨⟨ha,hb,ab⟩,_⟩|⟨⟨hb,ha,ba⟩,_⟩
    · exact ⟨ha,hb,ab⟩
    · exact ⟨ha,hb,ba.symm⟩
  · rintro ⟨ha,hb,ab⟩
    rcases lt_or_gt_of_ne (fun h => ab (injects ha hb h)) with h|h
    · exact Or.inl ⟨⟨ha,hb,ab⟩,h⟩
    · exact Or.inr ⟨⟨hb,ha,ab.symm⟩,h⟩

end Erdos132.FieldQuota
#print axioms Erdos132.FieldQuota.orientations_complete
