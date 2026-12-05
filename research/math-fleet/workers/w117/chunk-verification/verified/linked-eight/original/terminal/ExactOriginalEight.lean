import GreenEight
import OriginalBridge

namespace GreenHitting
theorem eight_excluded (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true) :
    ¬ ∀ x ∈ eightSeeds, f x = true := by
  intro hh
  have allLt : ∀ x ∈ eightSeeds, x < 278 := by simp [eightSeeds]
  have h : ∀ x ∈ eightSeeds, extend f x = true := fun x hx => by
    simpa [extend,allLt x hx] using hh x hx
  have hn := noTriple_of_cnf hf
  have hs := assume_ok hn (initial_of_cnf hf) eightSeeds h
  have eqs : same (assumeRed eightSeeds) s220 = true := by decide +kernel
  exact p220 hn (edges_of_cnf hf) ((same_eq eqs) ▸ hs)

end GreenHitting

#print axioms GreenHitting.eight_excluded
