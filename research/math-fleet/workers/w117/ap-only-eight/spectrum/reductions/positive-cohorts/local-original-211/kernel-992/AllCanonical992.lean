import Canonical992Assemble
import W117ExactCase992Leaf00Original
import W117ExactCase992Leaf01Original
import W117ExactCase992Leaf02Original
import W117ExactCase992Leaf03Original
import W117ExactCase992Leaf04Original
import W117ExactCase992Leaf05Original
import W117ExactCase992Leaf06Original
import W117ExactCase992Leaf07Original
import W117ExactCase992Leaf08Original

namespace W117Canonical992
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
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact guardModels f _ W117ExactGuardCase992Leaf00.reds W117ExactGuardCase992Leaf00.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase992Leaf00.original f hf)
  · exact guardModels f _ W117ExactGuardCase992Leaf01.reds W117ExactGuardCase992Leaf01.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase992Leaf01.original f hf)
  · exact guardModels f _ W117ExactGuardCase992Leaf02.reds W117ExactGuardCase992Leaf02.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase992Leaf02.original f hf)
  · exact guardModels f _ W117ExactGuardCase992Leaf03.reds W117ExactGuardCase992Leaf03.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase992Leaf03.original f hf)
  · exact guardModels f _ W117ExactGuardCase992Leaf04.reds W117ExactGuardCase992Leaf04.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase992Leaf04.original f hf)
  · exact guardModels f _ W117ExactGuardCase992Leaf05.reds W117ExactGuardCase992Leaf05.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase992Leaf05.original f hf)
  · exact guardModels f _ W117ExactGuardCase992Leaf06.reds W117ExactGuardCase992Leaf06.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase992Leaf06.original f hf)
  · exact guardModels f _ W117ExactGuardCase992Leaf07.reds W117ExactGuardCase992Leaf07.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase992Leaf07.original f hf)
  · exact guardModels f _ W117ExactGuardCase992Leaf08.reds W117ExactGuardCase992Leaf08.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardCase992Leaf08.original f hf)

end W117Canonical992
#print axioms W117Canonical992.original
