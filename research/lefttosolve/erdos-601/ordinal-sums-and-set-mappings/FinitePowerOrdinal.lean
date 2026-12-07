import FinitePowers
import OrdinalCopyTransport

/-! The registered ordinal statement at all positive finite powers of omega. -/

namespace OrdinalRay

open Ordinal

/-- All finite nonzero powers of omega satisfy the original path-or-independent-set
predicate for arbitrary simple graphs, with the inherited ordinal order. -/
theorem at_omega_pow_succ (n : ℕ) :
    Erdos601.HasPathOrIndepSetOfType.{0} (ω ^ (n+1)) := by
  apply ordinal_of_full_copy (FinitePowers.order n) _ (FinitePowers.order_type n)
  intro G hr
  obtain ⟨S, independent, large⟩ := FinitePowers.independent_large n G hr
  exact ⟨S, independent, FinitePowers.full_copy n S large⟩

end OrdinalRay

#print axioms OrdinalRay.at_omega_pow_succ
