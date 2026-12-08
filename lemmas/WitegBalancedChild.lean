prelude
import WitegBalance
import WitegChildState

namespace WitegBalancedChild
open WitegForest WitegBalance WitegChildState

private theorem next_distinct {tags pending later : List Nat} {chosen actual : List (Nat × Nat)}
    (pool : (tags ++ pending).Nodup) (slab : pending.Perm (actual.map Prod.fst ++ later))
    (choice : chosen.Perm actual) (retained : (kept tags chosen).2.reverse.Sublist tags) :
    (nextTags tags chosen ++ later).Nodup := by
  let ps := chosen.map Prod.fst
  let ks := (kept tags chosen).2
  have split : pending.Perm (ps ++ later) := slab.trans ((choice.map Prod.fst).symm.append_right later)
  have source := (split.append_left tags).nodup pool
  have small : (ks.reverse ++ (ps ++ later)).Nodup := (retained.append_right _).nodup source
  have forward := ((List.reverse_perm ks).append_right (ps ++ later)).nodup small
  have flipped := (List.perm_append_comm_assoc ks ps later).nodup forward
  have unsorted : ((ps ++ ks) ++ later).Nodup := by
    simpa only [List.append_assoc] using flipped
  exact ((List.mergeSort_perm (ps ++ ks) (fun x y => decide (x ≤ y))).symm.append_right later).nodup unsorted

private theorem next_sorted (tags : List Nat) (chosen : List (Nat × Nat)) :
    (nextTags tags chosen).Pairwise (· ≤ ·) := by
  have trans (a b c : Nat) (ab : decide (a ≤ b) = true) (bc : decide (b ≤ c) = true) :
      decide (a ≤ c) = true := decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
  have total (a b : Nat) : (decide (a ≤ b) || decide (b ≤ a)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Nat.le_total a b
  simpa only [nextTags, decide_eq_true_eq] using
    List.pairwise_mergeSort trans total (chosen.map Prod.fst ++ (kept tags chosen).2)

/-- A genuinely visited child simultaneously preserves the exact target
identity and the residual divisibility. Its sorted resources are distinct
from each other and from every still-pending donor. -/
theorem exists_child {tags pending later : List Nat} {actual candidates : List (Nat × Nat)}
    {L remaining m d a b : Nat} {r : Fraction}
    (parent : Balanced r pending m d a b) (pool : (tags ++ pending).Nodup)
    (slab : pending.Perm (actual.map Prod.fst ++ later))
    (tagpos : ∀ q ∈ tags, 0 < q)
    (tagprime : ∀ q ∈ tags, ∀ t, t ∣ q → t=1 ∨ t=q)
    (distinct : actual.Nodup) (covered : actual ⊆ candidates)
    (small : ∀ t ∈ actual.map Prod.snd, 0 < t ∧ t < L)
    (large : ∀ q ∈ actual.map Prod.fst ++ later, L ≤ q)
    (prime : ∀ q ∈ actual.map Prod.fst ++ later, ∀ t, t ∣ q → t=1 ∨ t=q)
    (ledger : (actual.map Prod.snd).prod * remaining ∣
      tags.prod * ((actual.map Prod.fst).prod * later.prod)) :
    ∃ chosen ∈ WitegFiniteAbundance.admissibleChoices tags.prod candidates,
      chosen.Perm actual ∧ (kept tags chosen).1 = 1 ∧
      remaining ∣ (nextTags tags chosen).prod * later.prod ∧
      (nextTags tags chosen).Pairwise (· ≤ ·) ∧ (nextTags tags chosen ++ later).Nodup ∧
      (∀ q ∈ nextTags tags chosen, q ∈ actual.map Prod.fst ∨ q ∈ tags) ∧
      Balanced (r.mul (Fraction.product ((chosen.map Prod.fst).map donorFactor))) later m d a b := by
  obtain ⟨chosen,hchosen,hperm,one,paid,origin⟩ :=
    represents_slab tagpos tagprime distinct covered small large prime ledger
  have affordable : (chosen.map Prod.snd).prod ∣ tags.prod :=
    of_decide_eq_true (List.mem_filter.mp hchosen).2
  have divides : tags.prod / (chosen.map Prod.snd).prod ∣ tags.prod :=
    ⟨_, by rw [Nat.mul_comm, Nat.mul_div_cancel' affordable]⟩
  have retained := (WitegTagConsume.consume_exact tagpos tagprime divides).2.2
  exact ⟨chosen,hchosen,hperm,one,paid,next_sorted tags chosen,
    next_distinct pool slab hperm retained,origin,advance parent slab hperm⟩

#print axioms exists_child
end WitegBalancedChild
