import FiveRed166
import AllFiveOriginal
import W117ExactFive166Leaf21604Original
import W117ExactFive166Leaf21605Original
import W117ExactFive166Leaf21606Original
import W117ExactFive166Leaf21607Original
import W117ExactFive166Leaf21608Original
import W117ExactFive166Leaf21609Original
import W117ExactFive166Leaf21610Original
import W117ExactFive166Leaf21611Original
import W117ExactFive166Leaf21612Original
import W117ExactFive166Leaf21613Original
import W117ExactFive166Leaf21614Original
import W117ExactFive166Leaf21615Original
import W117ExactFive166Leaf21616Original
import W117ExactFive166Leaf21617Original
import W117ExactFive166Leaf21618Original
import W117ExactFive166Leaf21619Original
import W117ExactFive166Leaf21620Original
import W117ExactFive166Leaf21621Original
import W117ExactFive166Leaf21622Original
import W117ExactFive166Leaf21623Original
import W117ExactFive166Leaf21624Original
import W117ExactFive166Leaf21625Original
import W117ExactFive166Leaf21626Original
import W117ExactFive166Leaf21627Original
import W117ExactFive166Leaf21628Original
import W117ExactFive166Leaf21629Original
import W117ExactFive166Leaf21630Original
import W117ExactFive166Leaf21631Original

namespace W117Five166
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
    (reds : ∀ i ∈ ([261,248,229,165,170] : List Nat), f i = true) : False := by
  apply fiveRed f hf _ reds
  intro c hc
  simp only [certifiedRows, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact guardModels f _ [170,203,229,248,261] [] (by decide +kernel) (by decide +kernel)
      (fun hr _ => W117Five171.globalFive f hf hr)
  · exact guardModels f _ W117ExactGuardFive166Leaf21604.reds W117ExactGuardFive166Leaf21604.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21604.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21605.reds W117ExactGuardFive166Leaf21605.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21605.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21606.reds W117ExactGuardFive166Leaf21606.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21606.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21607.reds W117ExactGuardFive166Leaf21607.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21607.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21608.reds W117ExactGuardFive166Leaf21608.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21608.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21609.reds W117ExactGuardFive166Leaf21609.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21609.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21610.reds W117ExactGuardFive166Leaf21610.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21610.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21611.reds W117ExactGuardFive166Leaf21611.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21611.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21612.reds W117ExactGuardFive166Leaf21612.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21612.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21613.reds W117ExactGuardFive166Leaf21613.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21613.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21614.reds W117ExactGuardFive166Leaf21614.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21614.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21615.reds W117ExactGuardFive166Leaf21615.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21615.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21616.reds W117ExactGuardFive166Leaf21616.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21616.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21617.reds W117ExactGuardFive166Leaf21617.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21617.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21618.reds W117ExactGuardFive166Leaf21618.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21618.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21619.reds W117ExactGuardFive166Leaf21619.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21619.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21620.reds W117ExactGuardFive166Leaf21620.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21620.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21621.reds W117ExactGuardFive166Leaf21621.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21621.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21622.reds W117ExactGuardFive166Leaf21622.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21622.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21623.reds W117ExactGuardFive166Leaf21623.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21623.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21624.reds W117ExactGuardFive166Leaf21624.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21624.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21625.reds W117ExactGuardFive166Leaf21625.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21625.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21626.reds W117ExactGuardFive166Leaf21626.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21626.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21627.reds W117ExactGuardFive166Leaf21627.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21627.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21628.reds W117ExactGuardFive166Leaf21628.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21628.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21629.reds W117ExactGuardFive166Leaf21629.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21629.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21630.reds W117ExactGuardFive166Leaf21630.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21630.original f hf)
  · exact guardModels f _ W117ExactGuardFive166Leaf21631.reds W117ExactGuardFive166Leaf21631.blues
      (by decide +kernel) (by decide +kernel) (W117ExactGuardFive166Leaf21631.original f hf)

end W117Five166
#print axioms W117Five166.globalFive
