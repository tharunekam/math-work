import E128Session46fb.D2Domain

/-!
Independent literal contract for the conditional D2 domain bridge.
Session sess-20261214-0605-46fb. These assertions bind the original graph,
the exact23-row system, the original normalized2/5 independent-set premise,
strict heavy-core domain, and ordered1/25 energy conclusion.
A complete CheckTree proof remains an explicit premise.
-/

set_option autoImplicit false

namespace E128Expected46fb

open scoped BigOperators

def literalD2Masks (k : Fin 21) : ℕ :=
  ![1038, 1052, 1336, 2360, 2416, 2528, 4544, 4615, 4739, 4801,
    5127, 5376, 8206, 8220, 8711, 8835, 8897, 10296, 10352, 10464, 10944] k

def literalD2Row (k : Fin 23) (i : Fin 14) : ℤ :=
  if h : k.val < 21 then
    if (literalD2Masks ⟨k.val, h⟩).testBit i.val then -1 else 0
  else if k.val = 21 then
    if i.val < 8 then 1 else 0
  else
    (if i = 0 then 1 else 0) - (if i = 5 then 1 else 0)

def literalD2Beta (k : Fin 23) : ℤ :=
  if k.val < 21 then -16 else if k.val = 21 then 20 else 0

theorem d2_masks_literal : ∀ k : Fin 21,
    E128Session46fb.D2Domain.independentMask k = literalD2Masks k := by
  intro k
  rfl

theorem d2_graph_literal : ∀ i j : Fin 14,
    E128Session46fb.D2Domain.graph.adj i j =
      if W9061604VegaDonors.donorRel true i j then 1 else 0 := by
  intro i j
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem d2_rows_literal : ∀ (k : Fin 23) (i : Fin 14),
    E128Session46fb.D2Domain.baseSystem.row k i = literalD2Row k i := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem d2_beta_literal : ∀ k : Fin 23,
    E128Session46fb.D2Domain.baseSystem.beta k = literalD2Beta k := by
  decide +kernel

/-- The original endpoint is written in full; no orientation or weakened
independent-set threshold appears among its weight hypotheses. -/
theorem d2_checked_tree_literal_endpoint
    (tree : E128Session1a4f.Compact.ProofTree 23)
    (hcheck : E128Session1a4f.Compact.CheckTree
      E128Session46fb.D2Domain.baseSystem E128Session46fb.D2Domain.graph tree) :
    ∀ w : Fin 14 → ℝ,
      (∀ i, 0 ≤ w i) →
      (∑ i, w i) = 1 →
      (∀ a : Fin 14 → Bool,
        (∀ i j, a i = true → a j = true →
          ¬ W9061604VegaDonors.donorRel true i j) →
        (∑ i, if a i then w i else 0) ≤ 2 / 5) →
      ((1 : ℝ) / 2 <
          ∑ i, if W9061604VegaDonors.selected (2 : Fin 4) i then w i else 0) ∧
        (∀ i, W9061604VegaDonors.occupied (2 : Fin 4) i = false → w i = 0) →
      ∃ t : Fin 14 → ℝ,
        (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
        (∑ i, t i) = 1 / 2 ∧
        W160Interpolation.edge (W9061604VegaDonors.donorRel true) t t ≤ 1 / 25 :=
  E128Session46fb.D2Domain.sparse_of_checked_tree tree hcheck

end E128Expected46fb
