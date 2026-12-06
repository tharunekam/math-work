import ColumnFlow

/-!
# The first interior boundary of a square packing

Before the first tile from the left edge ends, those same tiles exhaust the
height of every column. At the first end coordinate, the incoming tiles
therefore replace exactly the outgoing heights of left-edge tiles.
-/

namespace OblongColumnFlow
open OMA.S_mo_314229

/-- No second tile can start strictly before the first end of a left-edge tile. -/
theorem no_earlier_start {A : Finset ℕ} {s m : ℕ} {x : ℕ → ℕ} {r : ℕ → Bool}
    (load : ∀ i < s, loadAt A x r i = s)
    (leftWidth : ∀ l ∈ A, x l = 0 → m ≤ wd l (r l))
    {k : ℕ} (hk : k ∈ A) (inside : x k < s) (early : x k < m)
    (width : 0 < wd k (r k)) (height : 0 < ht k (r k)) : x k = 0 := by
  classical
  by_contra moved
  let term (i l : ℕ) := if x l ≤ i ∧ i < x l + wd l (r l) then ht l (r l) else 0
  have mono (l : ℕ) (hl : l ∈ A) : term 0 l ≤ term (x k) l := by
    by_cases hx : x l = 0
    · have bound := leftWidth l hl hx
      have hw : 0 < wd l (r l) := by omega
      have covers : x k < wd l (r l) := by omega
      simp [term, hx, hw, covers]
    · have h : ¬ x l ≤ 0 := by omega
      simp [term, h]
  have adds : term 0 k < term (x k) k := by
    have h : ¬ x k ≤ 0 := by omega
    have ends : x k < x k + wd k (r k) := by omega
    simpa [term, h, ends] using height
  have strict : loadAt A x r 0 < loadAt A x r (x k) :=
    Finset.sum_lt_sum mono ⟨k, hk, adds⟩
  rw [load 0 (by omega), load (x k) inside] at strict
  exact (Nat.lt_irrefl s) strict

/-- The first boundary can be tested using only the heights and widths of the
left-edge tiles and the tiles allowed to start at its coordinate. -/
theorem first_exchange (A : Finset ℕ) (s i : ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool)
    (positive : ∀ k ∈ A, 0 < wd k (r k) ∧ 0 < ht k (r k))
    (bounds : ∀ k ∈ A, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s)
    (cover : ∀ a < s, ∀ b < s, ∃! k, k ∈ A ∧ x k ≤ a ∧ a < x k + wd k (r k) ∧
      y k ≤ b ∧ b < y k + ht k (r k))
    (inside : i+1 < s) (leftWidth : ∀ k ∈ A, x k = 0 → i+1 ≤ wd k (r k)) :
    (∑ k ∈ A, if x k = i+1 then ht k (r k) else 0) =
      ∑ k ∈ A, if x k = 0 ∧ wd k (r k) = i+1 then ht k (r k) else 0 := by
  classical
  rw [interior_balance A s x y r (fun k hk => (positive k hk).1) bounds cover i inside]
  apply Finset.sum_congr rfl
  intro k hk
  have pos := positive k hk
  have iff : x k + wd k (r k) = i+1 ↔ x k = 0 ∧ wd k (r k) = i+1 := by
    constructor
    · intro he
      have early : x k < i+1 := by omega
      have zero := no_earlier_start (column_load A s x y r bounds cover)
        leftWidth hk (by omega) early pos.1 pos.2
      exact ⟨zero, by omega⟩
    · rintro ⟨zero, last⟩
      omega
  simp only [iff]

#print axioms no_earlier_start
#print axioms first_exchange
end OblongColumnFlow
