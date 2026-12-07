module
prelude
public import FormalConjectures.ErdosProblems.«41»
public import UnfoldedCubicDeadline

@[expose] public section
namespace Erdos41.KernelSignature

/-- Every injective labelling by members of an upstream B₃ set violates
the shifted cubic deadline somewhere in its first 2^45 positions. -/
theorem labelled_45 (A : Set Nat) (B : NtupleCondition A 3)
    (v : Fin (2^45) → Nat) (inj : Function.Injective v) (sites : ∀ i, v i ∈ A) :
    ∃ i : Fin (2^45), 0 < i.val + 1 ∧ (i.val + 1 + 17769884893)^3 < v i :=
  UnfoldedCubicDeadline.labelled_45 A B v inj sites

/-- A cubic violation occurs at a position strictly above 2^69. -/
theorem labelled_88 (A : Set Nat) (B : NtupleCondition A 3)
    (v : Fin (2^88) → Nat) (inj : Function.Injective v) (sites : ∀ i, v i ∈ A) :
    ∃ i : Fin (2^88), 2^69 < i.val + 1 ∧ (i.val + 1)^3 < v i :=
  UnfoldedCubicDeadline.labelled_88 A B v inj sites

end Erdos41.KernelSignature
#print axioms Erdos41.KernelSignature.labelled_45
#print axioms Erdos41.KernelSignature.labelled_88
