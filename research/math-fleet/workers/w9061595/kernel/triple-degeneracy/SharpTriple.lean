import CriticalKernel
namespace E19Seventeen
open Finset

/-- A packing attaining triple-intersection minimum degree ten. -/
def example17 : E19Critical.Family :=
  {{0,2,9},{0,3,4},{0,5,6},{0,7,10},
   {1,2,8},{1,3,5},{1,4,7},{1,6,10},
   {2,3,7},{2,4,6},{2,5,10},{3,6,8},
   {3,9,10},{4,5,9},{4,8,10},{5,7,8},
   {6,7,9}}

theorem sharp17 :
    example17.card = 17 ∧
    (∀ e ∈ example17, e.card = 3) ∧
    (∀ e ∈ example17, ∀ g ∈ example17, e ≠ g → (e ∩ g).card ≤ 1) ∧
    (∀ e ∈ example17, 10 ≤ E19Critical.degree example17 e) := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

#print axioms sharp17
end E19Seventeen
