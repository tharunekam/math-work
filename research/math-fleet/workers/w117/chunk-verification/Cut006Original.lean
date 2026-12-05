import Cut006Clause
import OriginalBridge

namespace GreenHitting

theorem cut6_originalClause (f : Nat → Bool)
    (hf : Green17Bridge.counterexampleCNF.eval f = true)
    (hr : ∀ x ∈ cut6RequiredRed, f x = true) :
    f 206 = true ∨ f 207 = true ∨ f 208 = true := by
  have small : ∀ x ∈ cut6RequiredRed, x < 278 := by simp [cut6RequiredRed]
  have he : ∀ x ∈ cut6RequiredRed, extend f x = true := fun x hx => by
    simpa [extend, small x hx] using hr x hx
  simpa [extend] using cut6_signedClause (noTriple_of_cnf hf) (edges_of_cnf hf)
    (initial_of_cnf hf) he

end GreenHitting

#print axioms GreenHitting.cut6_originalClause
