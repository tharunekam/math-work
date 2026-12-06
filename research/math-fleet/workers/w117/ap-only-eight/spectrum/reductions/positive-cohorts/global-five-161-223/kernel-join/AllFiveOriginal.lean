import FiveRed
import W117ExactFive161Leaf21603Original
import W117ExactFive161Leaf21604Original
import W117ExactFive161Leaf21605Original
import W117ExactFive161Leaf21606Original
import W117ExactFive161Leaf21607Original
import W117ExactFive161Leaf21608Original
import W117ExactFive161Leaf21609Original
import W117ExactFive161Leaf21610Original
import W117ExactFive161Leaf21611Original
import W117ExactFive161Leaf21612Original
import W117ExactFive161Leaf21613Original
import W117ExactFive161Leaf21614Original
import W117ExactFive161Leaf21615Original
import W117ExactFive161Leaf21616Original
import W117ExactFive161Leaf21617Original
import W117ExactFive161Leaf21619Original
import W117ExactFive161Leaf21620Original
import W117ExactFive161Leaf21621Original
import W117ExactFive161Leaf21622Original

namespace W117Five161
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

theorem globalFive (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (reds : ∀ i ∈ ([160,222,241,248,261] : List Nat), f i = true) : False := by
  apply fiveRed f hf _ reds
  intro c hc
  simp only [certifiedRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact guardModels f _ W117ExactGuardFive161Leaf21603.reds W117ExactGuardFive161Leaf21603.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21603.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21604.reds W117ExactGuardFive161Leaf21604.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21604.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21605.reds W117ExactGuardFive161Leaf21605.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21605.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21606.reds W117ExactGuardFive161Leaf21606.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21606.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21607.reds W117ExactGuardFive161Leaf21607.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21607.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21608.reds W117ExactGuardFive161Leaf21608.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21608.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21609.reds W117ExactGuardFive161Leaf21609.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21609.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21610.reds W117ExactGuardFive161Leaf21610.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21610.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21611.reds W117ExactGuardFive161Leaf21611.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21611.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21612.reds W117ExactGuardFive161Leaf21612.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21612.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21613.reds W117ExactGuardFive161Leaf21613.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21613.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21614.reds W117ExactGuardFive161Leaf21614.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21614.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21615.reds W117ExactGuardFive161Leaf21615.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21615.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21616.reds W117ExactGuardFive161Leaf21616.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21616.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21617.reds W117ExactGuardFive161Leaf21617.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21617.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21619.reds W117ExactGuardFive161Leaf21619.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21619.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21620.reds W117ExactGuardFive161Leaf21620.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21620.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21621.reds W117ExactGuardFive161Leaf21621.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21621.original f hf)
  · exact guardModels f _ W117ExactGuardFive161Leaf21622.reds W117ExactGuardFive161Leaf21622.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive161Leaf21622.original f hf)

end W117Five161
#print axioms W117Five161.globalFive
