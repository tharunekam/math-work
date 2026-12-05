import RamseyThreshold
import PrimeDensity

namespace Ramsey552.RamseyDensity
open SimpleGraph RamseyColorings

/-- All sufficiently large star sizes admit quadrilateral-versus-star colorings
with a square-root-size excess; the displayed coefficient tends to one. -/
theorem every_large (d : Nat) (positive : 0<d) :
    ∃ B, ∀ m≥B, ∃ k : Nat, 2≤k ∧ k%2=0 ∧ d*m.sqrt≤(d+1)*(k+4) ∧
      ∀ n≤m+k, ∃ C : SimpleGraph (Fin n), (cycleGraph 4).Free C ∧ (Star m).Free Cᶜ :=
  RamseyColorings.every_large PrimeDensity.primes d positive

theorem threshold_lower (d : Nat) (positive : 0<d) :
    ∃ B, ∀ m≥B, ∃ k : Nat, d*m.sqrt≤(d+1)*(k+4) ∧ m+k+1≤RamseyThreshold.threshold m := by
  obtain ⟨B,all⟩ := every_large d positive
  refine ⟨B,?_⟩
  intro m large
  obtain ⟨k,_,_,quality,avoid⟩ := all m large
  exact ⟨k,quality,RamseyThreshold.lower avoid⟩

#print axioms threshold_lower
#print axioms every_large
end Ramsey552.RamseyDensity
