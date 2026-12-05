import Mathlib

namespace W160VegaDeletion

/-- The ordered-label adjacency test on the Vega graphs with core size 3k−1. -/
def adj (k i j : ℕ) : Bool :=
  let n := 3*k-1
  let a := min i j
  let b := max i j
  if b < n then decide (k ≤ b-a ∧ b-a ≤ 2*k-1)
  else if a < n then
    let color := if a < k then 0 else if a < 2*k then 1 else 2
    decide (b-n < 6 ∧ (b-n)%3 = color)
  else
    let p := a-n
    let q := b-n
    if q < 6 then decide (q-p = 1 ∨ q-p = 5)
    else if q = 6 then decide (p < 6 ∧ p%2 = 0)
    else decide (q = 7 ∧ p < 7 ∧ (p = 6 ∨ p%2 = 1))

def embeddingTable : Fin 11 → Fin 16 → Fin 19 :=
  ![![1, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
    ![0, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18],
    ![0, 1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18],
    ![0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18],
    ![0, 2, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
    ![0, 1, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18],
    ![0, 1, 2, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18],
    ![0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18],
    ![0, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18],
    ![0, 1, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18],
    ![0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18]]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem all_core_deletions :
    ∀ d : Fin 11, (∀ i : Fin 16, (embeddingTable d i).val ≠ d.val) ∧
      (∀ i j : Fin 16, embeddingTable d i = embeddingTable d j → i = j) ∧
      (∀ i j : Fin 16,
        adj 3 i.val j.val = adj 4 (embeddingTable d i).val (embeddingTable d j).val) := by
  decide

/-- A maximal triangle-free, point-determining source embeds under every
homomorphism into a triangle-free graph. The two separation assumptions
make the injectivity argument independent of any graph library convention. -/
theorem injective_of_separating {V W : Type*}
    (s : V → V → Prop) (t : W → W → Prop) (f : V → W)
    (preserve : ∀ {x y}, s x y → t (f x) (f y))
    (irreflexive : ∀ x, ¬ t x x)
    (triangleFree : ∀ {x y z}, t x y → t y z → t z x → False)
    (separate : ∀ {x y}, x ≠ y → ¬ s x y →
      ∃ b c, s x b ∧ s b c ∧ s c y) : Function.Injective f := by
  intro x y h
  by_contra ne
  by_cases e : s x y
  · have bad := preserve e
    rw [h] at bad
    exact irreflexive _ bad
  · obtain ⟨b,c,hb,hbc,hcy⟩ := separate ne e
    have close := preserve hcy
    rw [← h] at close
    exact triangleFree (preserve hb) (preserve hbc) close

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem vega16_separates :
    ∀ x y : Fin 16, x ≠ y → adj 3 x y = false →
      ∃ b c : Fin 16, adj 3 x b = true ∧ adj 3 b c = true ∧ adj 3 c y = true := by
  decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem vega16_common_neighbor :
    ∀ x y : Fin 16, x ≠ y → adj 3 x y = false →
      ∃ z : Fin 16, adj 3 x z = true ∧ adj 3 z y = true := by
  decide

end W160VegaDeletion
