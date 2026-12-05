import W117ExactEightRedOriginal

namespace W117ExactGuardEightRed
theorem red_excluded (f : Nat → Bool) (hf : Green17Bridge.counterexampleCNF.eval f = true)
    (hr : ∀ x ∈ reds, f x = true) : False :=
  original f hf hr (by simp [blues])
end W117ExactGuardEightRed
#print axioms W117ExactGuardEightRed.red_excluded
