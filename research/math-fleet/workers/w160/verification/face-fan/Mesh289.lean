import ClosedMesh

/-! Exact integer facet data for the original weight simplex 289 under the
second graph automorphism. Residual order is 289, 338, 508, as at 1003. -/
namespace W160Mesh289
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev V := Fin 10
abbrev D := Fin 3

def labels : D → ℕ := ![289, 338, 508]
def action : V → V := ![1, 0, 3, 2, 5, 4, 7, 6, 8, 9]
def facet : D → V := ![1, 6, 6]
def normal : D → V → ℤ := ![![-6, -1, 4, -1, -1, -1, -1, -1, 4, -1], ![1, 6, 1, -4, 1, 1, 1, 1, -4, 1], ![1, 6, 1, -4, 1, 1, 1, 1, -4, 1]]
def original : D → V → V → ℤ := ![![![0, 0, 0, 0, 12, 12, 12, 12, 12, 0], ![0, 0, 12, 0, 12, 12, 0, 12, 12, 0], ![0, 0, 12, 12, 0, 0, 12, 12, 0, 12], ![0, 0, 12, 12, 0, 12, 12, 0, 0, 12], ![0, 0, 12, 12, 12, 0, 0, 12, 0, 12], ![0, 12, 0, 12, 12, 0, 0, 0, 12, 12], ![0, 12, 0, 12, 12, 0, 12, 0, 12, 0], ![0, 12, 12, 0, 0, 12, 12, 0, 0, 12], ![12, 0, 12, 0, 0, 12, 0, 0, 12, 12], ![12, 0, 12, 0, 0, 12, 0, 12, 12, 0]], ![![0, 0, 0, 0, 12, 12, 12, 12, 12, 0], ![0, 0, 12, 0, 12, 12, 0, 12, 12, 0], ![0, 0, 12, 12, 0, 12, 12, 0, 0, 12], ![0, 0, 12, 12, 12, 0, 0, 12, 0, 12], ![0, 12, 0, 12, 12, 0, 0, 0, 12, 12], ![0, 12, 0, 12, 12, 0, 12, 0, 12, 0], ![0, 12, 12, 0, 0, 12, 12, 0, 0, 12], ![12, 0, 0, 12, 12, 0, 0, 12, 0, 12], ![12, 0, 12, 0, 0, 12, 0, 0, 12, 12], ![12, 0, 12, 0, 0, 12, 0, 12, 12, 0]], ![![0, 0, 0, 0, 12, 12, 12, 12, 12, 0], ![0, 0, 12, 12, 0, 0, 12, 12, 0, 12], ![0, 0, 12, 12, 0, 12, 12, 0, 0, 12], ![0, 0, 12, 12, 12, 0, 0, 12, 0, 12], ![0, 12, 0, 12, 12, 0, 0, 0, 12, 12], ![0, 12, 0, 12, 12, 0, 12, 0, 12, 0], ![0, 12, 12, 0, 0, 12, 12, 0, 0, 12], ![12, 0, 0, 12, 12, 0, 0, 12, 0, 12], ![12, 0, 12, 0, 0, 12, 0, 0, 12, 12], ![12, 0, 12, 0, 0, 12, 0, 12, 12, 0]]]

def value (d : D) (i : V) : ℤ := ∑ x : V, original 0 i (action x) * normal d x
def atDonor (d : D) (i : V) : ℤ := ∑ x : V, original d i x * normal d x

theorem integer_values : ∀ (d : D) (i : V),
    value d i = (![![0, 0, 0, 0, 0, 0, 0, -120, 0, 0], ![0, -60, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -60, 0, 0, 0, 0, 0, 0, 0, 0]] : D → V → ℤ) d i := by
  decide +kernel

theorem strict_separators : ∀ d : D, (∀ i : V, value d i ≤ 0) ∧ ∃ i : V, value d i < 0 := by
  decide +kernel

theorem on_originals : ∀ (d : D) (i : V), 0 ≤ atDonor d i ∧
    (0 < atDonor d i ↔ i = facet d) := by
  decide +kernel

theorem excludes (a : V → ℝ) (ha : ∀ i, 0 < a i) (d : D) :
    (∑ i, a i * (value d i : ℝ)) < 0 := by
  obtain ⟨hne, i, hi⟩ := strict_separators d
  exact W160ClosedMesh.strict_row a (fun j => (value d j : ℝ)) ha
    (fun j => by exact_mod_cast hne j) ⟨i, by exact_mod_cast hi⟩

end W160Mesh289
