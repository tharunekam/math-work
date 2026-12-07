import CoprimeStock
import Converse

namespace W388CoprimeStock

theorem abundant_at_actual_jacobsthal {k r n : ℕ} (hn : 0 < n)
    (budget : n.primeFactors.card ≤ k) (a : ℕ) :
    r < ((Finset.range (Erdos970.jacobsthalFunction (k+r))).filter
      fun i => (a+i).Coprime n).card :=
  abundant hn budget (WheelPrimeCompression.jacobsthal_attained (k+r)) a

#print axioms abundant_at_actual_jacobsthal
end W388CoprimeStock
