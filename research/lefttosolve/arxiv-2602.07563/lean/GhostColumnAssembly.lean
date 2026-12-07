import GhostPhysicalTriangle
import GhostMixedEndpoints

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostColumnAssembly

open WastlundExponentialBoard WastlundGhostBoardLimit WastlundGhostBoardMatchingLimit
open WastlundGhostPhysicalTriangle WastlundGhostSwitch

def mixedCoefficient (m n j d : ℕ) (b : Fin n) (z : ℂ) : ℂ :=
  ∫ a, cubeSum d (mixedCubes (small (R:=Fin m) j univ b)
    (family (j+1) univ) z d) a ∂boardLaw m n

/-- At successor stage j+1, column zero is retained for ordinary edges in
the larger problem and is unavailable in the smaller problem. -/
def A (k m n : ℕ) (z : ℂ) : ℕ → ℕ → ℂ
  | 0, _ => 0
  | j+1, d => mixedCoefficient m (n-k+j+1) j d ⟨0, Nat.zero_lt_succ _⟩ z

theorem zero {k m n i : ℕ} (hm : k ≤ m) (hi : 1 ≤ i) (hik : i ≤ k) (z : ℂ) :
    F k m n z i 0 = A k m n z i 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  exact (WastlundGhostMixedEndpoints.actualZero (hik.trans hm) (by omega : j ≤ n-k+j)
    (⟨0, Nat.zero_lt_succ _⟩ : Fin (n-k+j+1)) z).symm

theorem top (k m n j : ℕ) (z : ℂ) : A k m n z (j+1) (j+1)=0 :=
  WastlundGhostMixedEndpoints.actualTop (m:=m) (⟨0,Nat.zero_lt_succ _⟩ : Fin (n-k+j+1)) z

end WastlundGhostColumnAssembly

#print axioms WastlundGhostColumnAssembly.zero
#print axioms WastlundGhostColumnAssembly.top
