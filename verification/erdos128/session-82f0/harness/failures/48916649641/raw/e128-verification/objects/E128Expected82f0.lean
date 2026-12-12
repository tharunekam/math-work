import E128Session82f0.Compact.Domain

/- Independent exact conditional bridge contract. The complete core theorem
is an explicit hypothesis. No concrete complete certificate is asserted.
Original VegaDonors semantics retain all upstream attribution. -/
set_option autoImplicit false

namespace E128Expected82f0
open scoped BigOperators
open E128Session82f0.Compact

/-- Coordinate masks independently fixed by the accepted graph audit. -/
def literalMasks : Array Nat := #[519, 526, 668, 1180, 1208, 1264, 2272, 2307, 2369, 2400, 2563, 2688, 4103, 4110, 4355, 4417, 5148, 5176, 5232, 5472]

def literalNormal (row : Fin 21) (i : Fin 13) : ℤ :=
  if row.val < 20 then
    40 * (if (literalMasks[row.val]!).testBit i.val then -1 else 0) + 16
  else
    40 * (if i.val ≤ 6 ∨ i.val = 8 then 1 else 0) - 20

/-- The original 28 undirected edges, symmetrized for ordered energy. -/
def literalEdges : List (Nat × Nat) := [(0, 3), (0, 4), (0, 5), (0, 7), (0, 10), (1, 4), (1, 5), (1, 6), (1, 7), (1, 10), (2, 5), (2, 6), (2, 8), (2, 11), (3, 6), (3, 8), (3, 11), (4, 8), (4, 11), (5, 9), (6, 9), (7, 8), (7, 12), (8, 9), (9, 10), (9, 12), (10, 11), (11, 12)]

def literalAdj (i j : Fin 13) : ℤ :=
  if (i.val, j.val) ∈ literalEdges ∨ (j.val, i.val) ∈ literalEdges then 1 else 0

private theorem literal_normal_eq : ∀ (row : Fin 21) (i : Fin 13),
    d1BaseSystem.normal row i = literalNormal row i := by
  decide +kernel

private theorem literal_adj_eq : ∀ i j : Fin 13,
    d1Adj i j = literalAdj i j := by
  decide +kernel

/-- Exactly twenty 2/5 independent-set rows (16/40), one heavy-half row
(20/40), and no branch rows. The full universal core is still a premise. -/
theorem exact_type
    (hcore : ∀ w : Fin 13 → ℝ,
      (∀ i, 0 ≤ w i) →
      (∀ row : Fin 21, 0 ≤ ∑ i : Fin 13, (literalNormal row i : ℝ) * w i) →
      ∃ t : Fin 13 → ℝ,
        (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
        (∑ i : Fin 13, t i) = (∑ i : Fin 13, w i) / 2 ∧
        (∑ i : Fin 13, ∑ j : Fin 13, (literalAdj i j : ℝ) * t i * t j) ≤
          (∑ i : Fin 13, w i)^2 / 25) :
    W9061604VegaDonors.SparseOn true
      (W9061604VegaDonors.ImageRegion (3 : Fin 4)) := by
  apply E128Session82f0.Compact.d1Sparse_of_core
  intro w hw hs
  have hrows : ∀ row : Fin 21,
      0 ≤ ∑ i : Fin 13, (literalNormal row i : ℝ) * w i := by
    intro row
    have h := hs row
    change 0 ≤ ∑ i : Fin 13, (d1BaseSystem.normal row i : ℝ) * w i at h
    simpa only [literal_normal_eq] using h
  obtain ⟨t, ht, hm, he⟩ := hcore w hw hrows
  refine ⟨t, ht, hm, ?_⟩
  change (∑ i : Fin 13, ∑ j : Fin 13, (d1Adj i j : ℝ) * t i * t j) ≤
    (∑ i : Fin 13, w i)^2 / 25
  simpa only [literal_adj_eq] using he

end E128Expected82f0
