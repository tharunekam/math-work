import FleetHelpers.ConcreteStationaryLeaf
import FleetHelpers.CubicForms
import FleetHelpers.StationaryForms
import Mathlib.Algebra.BigOperators.Fin

namespace FleetHelpers.Row8984
open scoped BigOperators
abbrev I := Fin 6

/-- Packed ordinary/repeated-coordinate tensor. Bit k of payload i j
specifies exactly the registered mask bit for the sorted triple i,j,k. -/
def payload : I → I → Nat := ![![4, 14, 51, 42, 52, 60], ![14, 17, 13, 53, 42, 56], ![51, 13, 50, 42, 5, 13], ![42, 53, 42, 21, 10, 7], ![52, 42, 5, 10, 1, 3], ![60, 56, 13, 7, 3, 3]]
def tensor (i j k : I) : ℤ := if (payload i j).testBit k.val then 1 else 0
theorem tensor_eq : ∀ i j k, tensor i j k = ConcreteStationaryLeaf.hit i j k := by decide +kernel

/-- Explicit dot product supports reduction in the kernel on finite integer data. -/
def dot (u v : I → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 + u 4 * v 4 + u 5 * v 5
theorem dot_sum (u v : I → ℤ) : dot u v = ∑ i, u i * v i := by
  simp [dot, Fin.sum_univ_succ, add_assoc]

def contract (u v w : I → ℤ) : ℤ :=
  dot u (fun i => dot v (fun j => dot w (fun k => 5 - 9 * tensor i j k)))

theorem contract_sum (u v w : I → ℤ) : contract u v w =
    ∑ i, ∑ j, ∑ k, (5 - 9 * tensor i j k) * u i * v j * w k := by
  simp only [contract,dot_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem cubic_leaf (r : I → I → ℤ)
    (cert : ∀ a b c, 0 ≤ contract (r a) (r b) (r c))
    (x : I → ℝ) (inside : ConeCertificates.generated (fun a i => (r a i : ℝ)) x)
    (mass : ∑ i, x i=1) : CubicForms.score tensor x ≤ 5/9 := by
  apply CubicForms.upper tensor r x inside mass
  simpa only [contract_sum] using cert
end FleetHelpers.Row8984
