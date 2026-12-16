import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-! Greedy nested Sidon prefixes and the obstruction for every skipped integer. -/

namespace DenseSidon

def Blocked (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, x + a = b + c

noncomputable def prefix : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => by
    classical
    exact if Blocked (prefix n) (n+1) then prefix n else insert (n+1) (prefix n)

theorem prefix_mono : Monotone prefix := by
  apply monotone_nat_of_le_succ
  intro n
  classical
  rw [prefix]
  split_ifs
  · exact le_rfl
  · exact Finset.subset_insert _ _

theorem prefix_interval (n : ℕ) {x : ℕ} (hx : x ∈ prefix n) : 1 ≤ x ∧ x ≤ n := by
  classical
  induction n with
  | zero => simp [prefix] at hx
  | succ n ih =>
    rw [prefix] at hx
    split_ifs at hx
    · have h := ih hx
      omega
    · rcases Finset.mem_insert.mp hx with rfl | old
      · omega
      · have h := ih old
        omega

theorem prefix_sidon (n : ℕ) : IsSidon (prefix n : Set ℕ) := by
  classical
  induction n with
  | zero => simp [prefix,IsSidon]
  | succ n ih =>
    rw [prefix]
    split_ifs with h
    · exact ih
    · rw [Finset.coe_insert, ← Set.union_singleton]
      apply (Set.IsSidon.insert ih).mpr
      right
      intro a ha b hb
      have amax := (prefix_interval n ha).2
      have bmax := (prefix_interval n hb).2
      exact ⟨by omega,fun c hc eq => h ⟨a,ha,b,hb,c,hc,eq⟩⟩

/-- Every positive integer has an additive representation by three points in its own prefix. -/
theorem represented_at (x : ℕ) (pos : 0 < x) : Blocked (prefix x) x := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  by_cases old : Blocked (prefix n) (n+1)
  · obtain ⟨a,ha,b,hb,c,hc,eq⟩ := old
    have inc := prefix_mono (Nat.le_succ n)
    exact ⟨a,inc ha,b,inc hb,c,inc hc,eq⟩
  · have inside : n+1 ∈ prefix (n+1) := by simp [prefix,old]
    exact ⟨n+1,inside,n+1,inside,n+1,inside,rfl⟩

/-- Cube-root counting holds for every prefix, with constant one. -/
theorem prefix_cubic_bound (N : ℕ) : N ≤ (prefix N).card ^ 3 := by
  classical
  let S := prefix N
  let triples := S ×ˢ (S ×ˢ S)
  let value (t : ℕ × (ℕ × ℕ)) := t.2.1 + t.2.2 - t.1
  have cover : Finset.Icc 1 N ⊆ triples.image value := by
    intro x hx
    obtain ⟨positive,upper⟩ := Finset.mem_Icc.mp hx
    obtain ⟨a,ha,b,hb,c,hc,eq⟩ := represented_at x positive
    have inc := prefix_mono upper
    apply Finset.mem_image.mpr
    refine ⟨(a,b,c),Finset.mem_product.mpr ⟨inc ha,Finset.mem_product.mpr ⟨inc hb,inc hc⟩⟩,?_⟩
    change b + c - a = x
    omega
  have bound := (Finset.card_le_card cover).trans Finset.card_image_le
  simpa [triples,S,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bound

end DenseSidon

#print axioms DenseSidon.prefix_sidon
#print axioms DenseSidon.represented_at
#print axioms DenseSidon.prefix_cubic_bound
