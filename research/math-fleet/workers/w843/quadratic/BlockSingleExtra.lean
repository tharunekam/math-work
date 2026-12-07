import BlockModulus

/-! A supported monomial incurs one exceptional prime across the whole family. -/

namespace Fleet687.Bonferroni

open Finset

/-- Core terms use only the even block orders. Correction terms can exceed one order by one. -/
theorem accumulated_one_extra (p x : ℕ) (Q : ℕ → Finset ℕ) (k cap : ℕ → ℕ) (n : ℕ)
    (hp : 1 ≤ p) (caps : ∀ j < n, 1 ≤ cap j ∧ cap j ≤ x)
    (size : ∀ j < n, ∀ a ∈ Q j, a ≤ cap j)
    (separate : ∀ j < n, Disjoint (accumulated p Q k j).carrier (Q j)) :
    let B := p * ∏ j ∈ range n, (cap j)^(2*k j)
    (∀ T ∈ (accumulated p Q k n).core, (∏ q ∈ T, q) ≤ B) ∧
    (∀ T ∈ (accumulated p Q k n).extra, (∏ q ∈ T, q) ≤ B*x) := by
  classical
  induction n with
  | zero =>
    constructor
    · intro T member
      have sub : T ⊆ ({p} : Finset ℕ) := by
        simpa [accumulated, SieveState.seed] using member
      rcases Finset.subset_singleton_iff.mp sub with empty | whole
      · simpa [empty] using hp
      · simp [whole]
    · intro T member
      simpa [accumulated, SieveState.seed] using member
  | succ n ih =>
    let s := accumulated p Q k n
    let A := (Q n).powerset.filter (fun T => T.card ≤ 2*k n)
    let C := (Q n).powersetCard (2*k n+1)
    let B := p * ∏ j ∈ range n, (cap j)^(2*k j)
    let V := (cap n)^(2*k n)
    have sep := separate n (by omega)
    have prior := fun (j : ℕ) (hj : j < n) => separate j (by omega)
    have val := accumulated_valid p Q k n prior
    have inherited := ih (fun j hj => caps j (by omega))
      (fun j hj => size j (by omega)) prior
    have split_prod (X Y : Finset ℕ) (left : X ⊆ s.carrier) (right : Y ⊆ Q n) :
        (∏ q ∈ X ∪ Y, q) = (∏ q ∈ X, q)*(∏ q ∈ Y, q) := by
      apply prod_union
      exact Finset.disjoint_left.mpr fun _ hx hy =>
        Finset.disjoint_left.mp sep (left hx) (right hy)
    have local_pow (Y : Finset ℕ) (sub : Y ⊆ Q n) (r : ℕ) (card : Y.card ≤ r) :
        (∏ q ∈ Y, q) ≤ (cap n)^r := by
      calc
        _ ≤ ∏ _q ∈ Y, cap n := prod_le_prod' (fun q member => size n (by omega) q (sub member))
        _ = (cap n)^Y.card := by simp
        _ ≤ _ := Nat.pow_le_pow_right (caps n (by omega)).1 card
    have next : p*(∏ j ∈ range (n+1), (cap j)^(2*k j)) = B*V := by
      dsimp [B,V]
      rw [prod_range_succ, Nat.mul_assoc]
    constructor
    · intro T membership
      change T ∈ joinFamilies s.core A at membership
      obtain ⟨⟨X,Y⟩, hxy, rfl⟩ := mem_image.mp membership
      obtain ⟨hX,hY⟩ := mem_product.mp hxy
      have small := mem_filter.mp hY
      have sub := mem_powerset.mp small.1
      rw [next, split_prod X Y (val.1 X hX) sub]
      exact Nat.mul_le_mul (inherited.1 X hX) (local_pow Y sub _ small.2)
    · intro T membership
      change T ∈ joinFamilies s.extra A ∪ joinFamilies s.core C at membership
      rcases mem_union.mp membership with old | fresh
      · obtain ⟨⟨X,Y⟩, hxy, rfl⟩ := mem_image.mp old
        obtain ⟨hX,hY⟩ := mem_product.mp hxy
        have small := mem_filter.mp hY
        have sub := mem_powerset.mp small.1
        rw [next, split_prod X Y (val.2.1 X hX) sub]
        calc
          _ ≤ (B*x)*V := Nat.mul_le_mul (inherited.2 X hX) (local_pow Y sub _ small.2)
          _ = _ := by ring
      · obtain ⟨⟨X,Y⟩, hxy, rfl⟩ := mem_image.mp fresh
        obtain ⟨hX,hY⟩ := mem_product.mp hxy
        have selected := mem_powersetCard.mp hY
        have exceptional : (∏ q ∈ Y, q) ≤ V*x := by
          calc
            _ ≤ (cap n)^(2*k n+1) := local_pow Y selected.1 _ selected.2.le
            _ = V*cap n := pow_succ ..
            _ ≤ V*x := Nat.mul_le_mul_left _ (caps n (by omega)).2
        rw [next, split_prod X Y (val.1 X hX) selected.1]
        calc
          _ ≤ B*(V*x) := Nat.mul_le_mul (inherited.1 X hX) exceptional
          _ = _ := by ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.accumulated_one_extra
