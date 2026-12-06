import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Choose.Basic

/-!
# Distinct residual sets in a deletion decision DAG

A singleton answer adds one removed label. Even if all paths to identical
residual sets are merged, each next set has at most its cardinality many
predecessor sets. Double counting therefore gives a binomial layer bound.
-/

namespace WheelExactStates

variable {α : Type*} [DecidableEq α]

/-- One labeled parent obtained by undoing a singleton deletion. -/
def parentOf (s t : Finset α) : Prop := s ∈ t.image (fun v => t.erase v)

private theorem count_layer {A B : Finset (Finset α)} {m j : ℕ}
    (size : ∀ t ∈ B, t.card = j+1)
    (extend : ∀ s ∈ A, ∃ g : Finset α, m ≤ g.card ∧
      ∀ v ∈ g, v ∉ s ∧ insert v s ∈ B) :
    A.card*m ≤ B.card*(j+1) := by
  classical
  apply Finset.card_mul_le_card_mul (parentOf (α := α))
  · intro s hs
    obtain ⟨g,hg,ok⟩ := extend s hs
    refine hg.trans (Finset.card_le_card_of_injOn (s := g) (t := B.bipartiteAbove parentOf s)
      (fun v => insert v s) ?_ ?_)
    · intro v hv
      obtain ⟨outside,mem⟩ := ok v hv
      apply (Finset.mem_bipartiteAbove parentOf).mpr
      refine ⟨mem, Finset.mem_image.mpr ⟨v,Finset.mem_insert_self _ _,?_⟩⟩
      exact Finset.erase_insert outside
    · intro a ha b _ eq
      change insert a s = insert b s at eq
      have h : a ∈ insert b s := by
        rw [← eq]
        exact Finset.mem_insert_self _ _
      exact (Finset.mem_insert.mp h).resolve_right (ok a ha).1
  · intro t ht
    have sub : A.bipartiteBelow parentOf t ⊆ t.image (fun v => t.erase v) :=
      fun _ h => ((Finset.mem_bipartiteBelow parentOf).mp h).2
    calc
      _ ≤ (t.image (fun v => t.erase v)).card := Finset.card_le_card sub
      _ ≤ t.card := Finset.card_image_le
      _ = j+1 := size t ht

/-- It suffices to keep the family of distinct reachable sets, regardless of path merging. -/
theorem binomial_layer {n depth : ℕ} (F : ℕ → Finset (Finset α))
    (root : (F 0).Nonempty)
    (size : ∀ i ≤ depth, ∀ s ∈ F i, s.card = i)
    (extend : ∀ i < depth, ∀ s ∈ F i, ∃ g : Finset α, n-i ≤ g.card ∧
      ∀ v ∈ g, v ∉ s ∧ insert v s ∈ F (i+1)) :
    n.choose depth ≤ (F depth).card := by
  have bound (i : ℕ) (hi : i ≤ depth) : n.choose i ≤ (F i).card := by
    induction i with
    | zero => simpa using Finset.card_pos.mpr root
    | succ j ih =>
      have hj : j < depth := by omega
      have step := count_layer (size (j+1) hi) (extend j hj)
      have mult : n.choose (j+1)*(j+1) ≤ (F (j+1)).card*(j+1) := calc
        n.choose (j+1)*(j+1) = n.choose j*(n-j) := Nat.choose_succ_right_eq n j
        _ ≤ (F j).card*(n-j) := Nat.mul_le_mul_right _ (ih (by omega))
        _ ≤ (F (j+1)).card*(j+1) := step
      exact Nat.le_of_mul_le_mul_right mult (Nat.succ_pos j)
  exact bound depth le_rfl

set_option maxRecDepth 65536 in
/-- The 124-singleton specialization. The concrete interval incidence is checked separately. -/
theorem graph32_layer_four (F : ℕ → Finset (Finset α))
    (root : (F 0).Nonempty)
    (size : ∀ i ≤ 4, ∀ s ∈ F i, s.card = i)
    (extend : ∀ i < 4, ∀ s ∈ F i, ∃ g : Finset α, 124-i ≤ g.card ∧
      ∀ v ∈ g, v ∉ s ∧ insert v s ∈ F (i+1)) :
    9381251 ≤ (F 4).card := by
  have h := binomial_layer (n := 124) F root size extend
  have eq : Nat.choose 124 4 = 9381251 := by
    have h1 : (Nat.choose 124 1)*1 = 1*124 := by
      simpa only [Nat.choose_zero_right, Nat.sub_zero] using Nat.choose_succ_right_eq 124 0
    have h2 : (Nat.choose 124 2)*2 = (Nat.choose 124 1)*123 :=
      Nat.choose_succ_right_eq 124 1
    have h3 : (Nat.choose 124 3)*3 = (Nat.choose 124 2)*122 :=
      Nat.choose_succ_right_eq 124 2
    have h4 : (Nat.choose 124 4)*4 = (Nat.choose 124 3)*121 :=
      Nat.choose_succ_right_eq 124 3
    omega
  simpa only [eq] using h

#print axioms binomial_layer
#print axioms graph32_layer_four

end WheelExactStates
