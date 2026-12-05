import W117ExactSevenRedOriginal

namespace W117ExactGuardSevenRed
theorem red_excluded (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    (hr : ∀ x ∈ reds, f x = true) : False :=
  original f hf hr (by simp [blues])
end W117ExactGuardSevenRed
#print axioms W117ExactGuardSevenRed.red_excluded
