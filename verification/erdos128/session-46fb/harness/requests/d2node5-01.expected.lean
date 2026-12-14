import E128Session46fb.D2Node5Root

set_option autoImplicit false
namespace E128Expected46fb
open scoped BigOperators
universe u
def tab {α : Type u} (xs : List α) : Fin xs.length → α := fun i => xs.get i

def expectedRows : Fin 27 → Fin 14 → ℤ := tab [tab [0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0], tab [0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0], tab [0, 0, 0, (-1), (-1), (-1), 0, 0, (-1), 0, (-1), 0, 0, 0], tab [0, 0, 0, (-1), (-1), (-1), 0, 0, (-1), 0, 0, (-1), 0, 0], tab [0, 0, 0, 0, (-1), (-1), (-1), 0, (-1), 0, 0, (-1), 0, 0], tab [0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), 0, 0, (-1), 0, 0], tab [0, 0, 0, 0, 0, 0, (-1), (-1), (-1), 0, 0, 0, (-1), 0], tab [(-1), (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, (-1), 0], tab [(-1), (-1), 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, (-1), 0], tab [(-1), 0, 0, 0, 0, 0, (-1), (-1), 0, (-1), 0, 0, (-1), 0], tab [(-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0], tab [0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, (-1), 0], tab [0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1)], tab [0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, (-1)], tab [(-1), (-1), (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, (-1)], tab [(-1), (-1), 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, (-1)], tab [(-1), 0, 0, 0, 0, 0, (-1), (-1), 0, (-1), 0, 0, 0, (-1)], tab [0, 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, (-1), 0, (-1)], tab [0, 0, 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, (-1), 0, (-1)], tab [0, 0, 0, 0, 0, (-1), (-1), (-1), 0, 0, 0, (-1), 0, (-1)], tab [0, 0, 0, 0, 0, 0, (-1), (-1), 0, (-1), 0, (-1), 0, (-1)], tab [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], tab [1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0], tab [0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1], tab [0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0], tab [0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0], tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1]]
def expectedBeta : Fin 27 → ℤ := tab [(-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), (-16), 20, 0, 20, 20, 20, 20]

theorem bulk_adjacency_literal : ∀ i j : Fin 14,
    E128Session46fb.D2Node5Common.emittedAdj i j =
      if W9061604VegaDonors.donorRel true i j then 1 else 0 :=
  E128Session46fb.D2Node5Common.adjacency_match

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem bulk_seed_rows_literal : ∀ (k : Fin 27) (i : Fin 14),
    E128Session46fb.D2Node5Common.seedSystem.row k i = expectedRows k i := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem bulk_seed_beta_literal : ∀ k : Fin 27,
    E128Session46fb.D2Node5Common.seedSystem.beta k = expectedBeta k := by
  decide +kernel

/-- The full seed path remains in the exact row premise. No closed donor is asserted. -/
theorem bulk_conditional_core_literal (w : Fin 14 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ k : Fin 27, 0 ≤ ∑ i : Fin 14,
      (((40 * expectedRows k i - expectedBeta k : ℤ) : ℝ) * w i)) :
    ∃ t : Fin 14 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
      (∑ i, t i) = (∑ i, w i) / 2 ∧
      W160Interpolation.edge (W9061604VegaDonors.donorRel true) t t ≤
        (∑ i, w i)^2 / 25 := by
  have hsys : E128Session46fb.D2Node5Common.seedSystem.Holds w := by
    intro k
    change 0 ≤ ∑ i : Fin 14,
      (((40 * E128Session46fb.D2Node5Common.seedSystem.row k i -
        E128Session46fb.D2Node5Common.seedSystem.beta k : ℤ) : ℝ) * w i)
    simpa only [bulk_seed_rows_literal, bulk_seed_beta_literal] using hs k
  obtain ⟨t, ht, hm, he⟩ := E128Session46fb.D2Node5Root.core w hw hsys
  refine ⟨t, ht, hm, ?_⟩
  rw [E128Session46fb.D2Domain.energy_eq_original] at he
  exact he

end E128Expected46fb
