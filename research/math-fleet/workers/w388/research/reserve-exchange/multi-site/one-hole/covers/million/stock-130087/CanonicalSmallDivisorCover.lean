import FormalConjectures.ErdosProblems.«687»
import PrimeProgressions

/-! Translate a common prime residue cover into the registered Jacobsthal lower bound. -/

namespace W388CutoffBridge

/-- A common assignment of prime classes covering an initial interval gives a
    lower bound for the registered Jacobsthal covering function. -/
theorem lower_of_prime_class_cover {x h : Nat}
    (certificate : ∃ b : Nat → Nat, ∀ n, 1 ≤ n → n ≤ h →
      ∃ p, p ≤ x ∧ W388PrimeProgressions.PrimeByDivisors p ∧ n % p = b p % p) :
    h ≤ Erdos687.Y x := by
  obtain ⟨b,covered⟩ := certificate
  have member : Green46.IsCoveredByResidues x h := by
    refine ⟨b,fun n hn => ?_⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
    obtain ⟨p,bound,prime,hit⟩ := covered n lo hi
    exact ⟨p,bound,Nat.prime_def_lt'.mpr prime,hit⟩
  exact le_csSup (s := {y : ℕ | Green46.IsCoveredByResidues x y})
    ⟨primorial x, fun _ hcov => (Erdos687.lt_primorial_of_isCoveredByResidues hcov).le⟩ member

end W388CutoffBridge

#print axioms W388CutoffBridge.lower_of_prime_class_cover
