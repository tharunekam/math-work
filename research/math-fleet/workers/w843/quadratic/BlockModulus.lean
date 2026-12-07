import BlockIteration
import BlockSupport

/-! Exact carrier and product bounds of every accumulated monomial. -/

namespace Fleet687.Bonferroni

open Finset

theorem accumulated_carrier {ι : Type*} [DecidableEq ι] (p : ι) (Q : ℕ → Finset ι)
    (k : ℕ → ℕ) (n : ℕ) :
    (accumulated p Q k n).carrier = {p} ∪ (range n).biUnion Q := by
  induction n with
  | zero => simp [accumulated, SieveState.seed]
  | succ n ih =>
    change (accumulated p Q k n).carrier ∪ Q n = _
    rw [ih, Finset.range_add_one, biUnion_insert]
    ac_rfl

/-- Each support modulus is bounded by the product of the permitted single-block
maxima and the initial prime. The two correction branches use the same bound. -/
theorem accumulated_modulus (p : ℕ) (Q : ℕ → Finset ℕ) (k D : ℕ → ℕ) (n : ℕ)
    (hp : 1 ≤ p) (base : ∀ j < n, 1 ≤ D j) (size : ∀ j < n, ∀ a ∈ Q j, a ≤ D j)
    (separate : ∀ j < n, Disjoint (accumulated p Q k j).carrier (Q j)) :
    ∀ T ∈ (accumulated p Q k n).core ∪ (accumulated p Q k n).extra,
      (∏ q ∈ T, q) ≤ p * ∏ j ∈ range n, (D j)^(2*k j+1) := by
  classical
  induction n with
  | zero =>
    intro T hT
    have sub : T ⊆ ({p} : Finset ℕ) := by simpa [accumulated, SieveState.seed] using hT
    rcases Finset.subset_singleton_iff.mp sub with empty | whole
    · simpa [empty] using hp
    · simp [whole]
  | succ n ih =>
    let s := accumulated p Q k n
    let A := (Q n).powerset.filter (fun T => T.card ≤ 2*k n)
    let B := (Q n).powersetCard (2*k n+1)
    have sep := separate n (by omega)
    have prior := fun (j : ℕ) (hj : j < n) => separate j (by omega)
    have val := accumulated_valid p Q k n prior
    have inherited := ih (fun j hj => base j (by omega)) (fun j hj => size j (by omega)) prior
    have combine (X Y : Finset ℕ) (previous : X ∈ s.core ∪ s.extra)
        (right : Y ⊆ Q n) (card : Y.card ≤ 2*k n+1) :
        (∏ q ∈ X ∪ Y, q) ≤ p * ∏ j ∈ range (n+1), (D j)^(2*k j+1) := by
      have left : X ⊆ s.carrier := by
        rcases mem_union.mp previous with hx | hx
        · exact val.1 _ hx
        · exact val.2.1 _ hx
      have no : Disjoint X Y := Finset.disjoint_left.mpr fun _ hx hy =>
        Finset.disjoint_left.mp sep (left hx) (right hy)
      have local_product : (∏ q ∈ Y, q) ≤ (D n)^(2*k n+1) := by
        calc
          _ ≤ ∏ _q ∈ Y, D n := Finset.prod_le_prod' (fun q hq => size n (by omega) q (right hq))
          _ = (D n)^Y.card := by simp
          _ ≤ _ := Nat.pow_le_pow_right (base n (by omega)) card
      rw [prod_union no, prod_range_succ, ← Nat.mul_assoc]
      exact Nat.mul_le_mul (inherited _ previous) local_product
    intro T membership
    change T ∈ joinFamilies s.core A ∪ (joinFamilies s.extra A ∪ joinFamilies s.core B) at membership
    rcases mem_union.mp membership with good | extra
    · obtain ⟨⟨X,Y⟩, hxy, rfl⟩ := mem_image.mp good
      obtain ⟨hX,hY⟩ := mem_product.mp hxy
      have sizeY := mem_filter.mp hY
      exact combine X Y (mem_union_left _ hX) (mem_powerset.mp sizeY.1) (sizeY.2.trans (Nat.le_succ _))
    · rcases mem_union.mp extra with priorExtra | lastExtra
      · obtain ⟨⟨X,Y⟩, hxy, rfl⟩ := mem_image.mp priorExtra
        obtain ⟨hX,hY⟩ := mem_product.mp hxy
        have sizeY := mem_filter.mp hY
        exact combine X Y (mem_union_right _ hX) (mem_powerset.mp sizeY.1) (sizeY.2.trans (Nat.le_succ _))
      · obtain ⟨⟨X,Y⟩, hxy, rfl⟩ := mem_image.mp lastExtra
        obtain ⟨hX,hY⟩ := mem_product.mp hxy
        have sizeY := mem_powersetCard.mp hY
        exact combine X Y (mem_union_left _ hX) sizeY.1 sizeY.2.le

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.accumulated_carrier
#print axioms Fleet687.Bonferroni.accumulated_modulus

