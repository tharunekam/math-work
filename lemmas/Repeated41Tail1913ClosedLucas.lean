import Repeated41TailPratt
import Repeated41Tail1913Lucas

namespace Repeated41Tail1913Primes
open Repeated41TailRows Repeated41TailPratt
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem product_agrees (fs : List (Nat × Nat)) :
    Repeated41Tail1913Lucas.factorProduct fs = Repeated41TailPratt.factorProduct fs := by
  induction fs with
  | nil => rfl
  | cons f tail ih =>
    obtain ⟨q,e⟩ := f
    change q^e * Repeated41Tail1913Lucas.factorProduct tail =
      q^e * Repeated41TailPratt.factorProduct tail
    rw [ih]

/-- The original repeated-41 Pratt verifier's Lucas premise follows from the
finite counting argument for powers of the witness. -/
theorem closedLucas : Repeated41TailPratt.Lucas := by
  intro p a fs big prod ret proper
  apply Repeated41Tail1913Lucas.scalarLucas p a big ret
  intro q hq hd
  have hp : Repeated41Tail1913Lucas.factorProduct fs = p-1 := (product_agrees fs).trans prod
  obtain ⟨f, hf, eq⟩ := Repeated41Tail1913Lucas.factorMember
    Repeated41Tail1913Lucas.naturalFactorRules hq fs (fun f hf => (proper f hf).1)
    (hp.symm ▸ hd)
  rw [← eq]
  exact (proper f hf).2

end Repeated41Tail1913Primes

#print axioms Repeated41Tail1913Primes.closedLucas
