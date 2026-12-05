import CatalogBridge
import ConsecutiveTriple

namespace AdjacentMoments
open Finset
open scoped BigOperators

theorem row_three_successive (u : ℕ) :
    row {u,u+1,u+2} 3 = tripleTarget (u+1) := by
  have h0 : row ∅ = fun _ => 1 := by funext d; simp [row]
  have ha : u ∉ (∅ : Finset ℕ) := by simp
  have hb : u+1 ∉ insert u (∅ : Finset ℕ) := by simp
  have hc : u+2 ∉ insert (u+1) (insert u (∅ : Finset ℕ)) := by
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false]; omega
  have h1 := funext (row_insert ha)
  have h2 := funext (row_insert hb)
  have h3 := funext (row_insert hc)
  have hs : ({u,u+1,u+2} : Finset ℕ) = insert (u+2) (insert (u+1) (insert u ∅)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
    tauto
  rw [hs,h3,h2,h1,h0]
  rfl

/-- Universal ordinary support and universal translate for three consecutive
    exceptional indices, in the original finite-powerset presentation. -/
theorem no_row_three_successive (S : Finset ℕ) (u : ℕ) :
    (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      row {u,u+1,u+2} 3 := by
  intro he
  have hx : row S 1 = tripleTarget (u+1) := by
    rw [←row_three_successive u]
    simpa only [row, Nat.one_ascFactorial] using he
  exact consecutive_three_all_shifts (u+1) (hx ▸ extends_row S)

#print axioms no_row_three_successive
end AdjacentMoments
