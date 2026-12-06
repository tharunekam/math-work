import Canonical1874Assemble
import W117ExactCase1874Leaf00Original
import W117ExactCase1874Leaf01Original
import W117ExactCase1874Leaf02Original
import W117ExactCase1874Leaf03Original
import W117ExactCase1874Leaf04Original
import W117ExactCase1874Leaf05Original
import W117ExactCase1874Leaf06Original
import W117ExactCase1874Leaf07Original
import W117ExactCase1874Leaf08Original
import W117ExactCase1874Leaf09Original
import W117ExactCase1874Leaf10Original
import W117ExactCase1874Leaf11Original
import W117ExactCase1874Leaf12Original
import W117ExactCase1874Leaf13Original
import W117ExactCase1874Leaf14Original
import W117ExactCase1874Leaf15Original
import W117ExactCase1874Leaf16Original
import W117ExactCase1874Leaf17Original
import W117ExactCase1874Leaf18Original
import W117ExactCase1874Leaf19Original
import W117ExactCase1874Leaf20Original
import W117ExactCase1874Leaf21Original
import W117ExactCase1874Leaf22Original
import W117ExactCase1874Leaf23Original

namespace W117Canonical1874
open Green17Bridge

theorem guardModels (f : Nat → Bool) (c : CNF.Clause Nat) (reds blues : List Nat)
    (rcheck : reds.all (fun i => decide ((i, false) ∈ c)) = true)
    (bcheck : blues.all (fun i => decide ((i, true) ∈ c)) = true)
    (excludes : (∀ i ∈ reds, f i = true) → (∀ i ∈ blues, f i = false) → False) :
    c.eval f = true := by
  by_contra no
  apply excludes
  · intro i hi
    cases h : f i with
    | true => rfl
    | false =>
      exfalso
      apply no
      exact List.any_eq_true.mpr ⟨(i, false), of_decide_eq_true (List.all_eq_true.mp rcheck i hi), by simp [h]⟩
  · intro i hi
    cases h : f i with
    | false => rfl
    | true =>
      exfalso
      apply no
      exact List.any_eq_true.mpr ⟨(i, true), of_decide_eq_true (List.all_eq_true.mp bcheck i hi), by simp [h]⟩

theorem original (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (holds : ∀ p ∈ signedGuard, f p.1 = p.2) : False := by
  apply assemble f hf _ holds
  intro c hc
  simp only [certifiedRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact guardModels f _ W117ExactGuardCase1874Leaf00.reds W117ExactGuardCase1874Leaf00.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf00.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf01.reds W117ExactGuardCase1874Leaf01.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf01.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf02.reds W117ExactGuardCase1874Leaf02.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf02.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf03.reds W117ExactGuardCase1874Leaf03.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf03.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf04.reds W117ExactGuardCase1874Leaf04.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf04.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf05.reds W117ExactGuardCase1874Leaf05.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf05.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf06.reds W117ExactGuardCase1874Leaf06.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf06.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf07.reds W117ExactGuardCase1874Leaf07.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf07.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf08.reds W117ExactGuardCase1874Leaf08.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf08.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf09.reds W117ExactGuardCase1874Leaf09.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf09.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf10.reds W117ExactGuardCase1874Leaf10.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf10.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf11.reds W117ExactGuardCase1874Leaf11.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf11.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf12.reds W117ExactGuardCase1874Leaf12.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf12.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf13.reds W117ExactGuardCase1874Leaf13.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf13.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf14.reds W117ExactGuardCase1874Leaf14.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf14.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf15.reds W117ExactGuardCase1874Leaf15.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf15.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf16.reds W117ExactGuardCase1874Leaf16.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf16.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf17.reds W117ExactGuardCase1874Leaf17.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf17.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf18.reds W117ExactGuardCase1874Leaf18.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf18.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf19.reds W117ExactGuardCase1874Leaf19.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf19.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf20.reds W117ExactGuardCase1874Leaf20.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf20.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf21.reds W117ExactGuardCase1874Leaf21.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf21.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf22.reds W117ExactGuardCase1874Leaf22.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf22.original f hf)
  · exact guardModels f _ W117ExactGuardCase1874Leaf23.reds W117ExactGuardCase1874Leaf23.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase1874Leaf23.original f hf)

end W117Canonical1874
#print axioms W117Canonical1874.original
