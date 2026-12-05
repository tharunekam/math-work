import MobileFamily
import MobileDensity
import PackingClique
import WeightedBlockers

open Finset

namespace Erdos19Packing

/-- A failed coloring after deleting a minimum-rank line forces t² lines of
that same rank to meet every color, even if other lines have much larger rank. -/
theorem minimum_mobile_family {n t : ℕ} (K : Finset (Finset (Fin n))) (x : Finset (Fin n))
    (c : Finset (Fin n) → Fin n) (hx : x ∈ K) (rankX : x.card = t) (ht : 2 ≤ t)
    (size : ∀ A ∈ K, t ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (old : ∀ A ∈ K, ∀ B ∈ K, A ≠ x → B ≠ x → A ≠ B → c A = c B → Disjoint A B)
    (bad : ¬ ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B) :
    ∃ U : Finset (Finset (Fin n)), t * t ≤ U.card ∧
      (∀ y ∈ U, y ∈ K.erase x ∧ (x ∩ y).Nonempty ∧ y.card = t) ∧
      (∀ y ∈ U, ∀ i, ∃ a ∈ K.erase x, (y ∩ a).Nonempty ∧ c a = i) := by
  classical
  let T := (K.erase x).filter (fun A => (x ∩ A).Nonempty)
  obtain ⟨_, nt, S, st, many, forced⟩ := mobile_family K x c hx old bad
  have budget := weighted_blocker_capacity K hx linear
  rw [rankX] at budget
  have tn : t ≤ n := by simpa only [← rankX, Fintype.card_fin] using card_le_univ x
  have enough := minimum_mobile_count T S ht tn
    (fun A hA => size A (mem_of_mem_erase (mem_filter.mp hA).1)) st nt many budget
  refine ⟨S.filter (fun A => A.card = t), enough, ?_, ?_⟩
  · intro y hy
    obtain ⟨ys, yr⟩ := mem_filter.mp hy
    obtain ⟨ye, yx⟩ := mem_filter.mp (st ys)
    exact ⟨ye,yx,yr⟩
  · intro y hy i
    obtain ⟨a, ha, col, meet⟩ := (forced y (mem_filter.mp hy).1).1 i
    exact ⟨a,ha,meet,col⟩

/-- A rank-weighted obstruction involving the other lines disjoint from x.
There is no upper bound on their ranks. -/
theorem minimum_rank_density {n t : ℕ} (K : Finset (Finset (Fin n))) (x : Finset (Fin n))
    (c : Finset (Fin n) → Fin n) (hx : x ∈ K) (rankX : x.card = t) (ht : 2 ≤ t)
    (size : ∀ A ∈ K, t ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (old : ∀ A ∈ K, ∀ B ∈ K, A ≠ x → B ≠ x → A ≠ B → c A = c B → Disjoint A B)
    (bad : ¬ ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B) :
    (t * t) * (n + 1 - ((n - 1) / (t - 1) + (t - 1) * (t - 1))) ≤
      ∑ A ∈ (K.erase x).filter (fun A => ¬ (x ∩ A).Nonempty), t * A.card := by
  obtain ⟨U, many, spec, blocked⟩ := minimum_mobile_family K x c hx rankX ht size linear old bad
  have bound := weighted_mobile_density_bound K U hx ht size rankX
    (fun y hy => (spec y hy).2.2) linear (fun y hy => ⟨(spec y hy).1, (spec y hy).2.1⟩) c blocked
  exact (Nat.mul_le_mul_right _ many).trans bound

end Erdos19Packing
