import lemmas.DyadicRankF2f3.Rank

/- Explicit expected types, independently stated for the substantive results.
   This file is a verification artifact, not an upstream submission. -/
open DyadicRankF2f3

example {coin budget : Nat} (aligned : coin ∣ budget) (small : coin < budget) :
    budget ≤ 2 * (budget - coin) := DyadicSubtreeCount.proper_divisor_gap aligned small
example (coins : List Nat) (budget : Nat)
    (aligned : ∀ c ∈ coins, c ∣ budget)
    (ordered : coins.Pairwise (fun a b => b ∣ a)) (below : coins.sum < budget) :
    budget ≤ 2^coins.length * (budget - coins.sum) :=
  DyadicSubtreeCount.gap_bound coins budget aligned ordered below
example (coins : List Nat) (budget r : Nat)
    (aligned : ∀ c ∈ coins, c ∣ budget)
    (ordered : coins.Pairwise (fun a b => b ∣ a)) (below : coins.sum < budget)
    (near : 2^r * (budget - coins.sum) < budget) : r < coins.length :=
  DyadicSubtreeCount.count_above_threshold coins budget r aligned ordered below near
example (fine : List Nat) (budget coarse unit r : Nat)
    (ca : unit ∣ coarse) (ba : unit ∣ budget)
    (aligned : ∀ c ∈ fine, c ∣ budget - coarse)
    (ordered : fine.Pairwise (fun a b => b ∣ a))
    (below : coarse + fine.sum < budget)
    (near : 2^r * (budget - (coarse + fine.sum)) < unit) : r < fine.length :=
  DyadicSubtreeCount.fine_count fine budget coarse unit r ca ba aligned ordered below near

example (n : Nat) : 2 * triangle n = n * (n + 1) := twice_triangle n
example (ranks : List Nat) (j : Nat) :
    ((ranks.map (fun h => h - 1)).filter (fun h => j < h)).length =
    (ranks.filter (fun h => j + 1 < h)).length := pred_tail_count ranks j
example (ranks : List Nat) :
    (ranks.map (fun h => h - 1)).sum +
    (ranks.filter (fun h => 0 < h)).length = ranks.sum := pred_sum_add_count ranks
example (ranks : List Nat) (L : Nat)
    (tails : ∀ j, j < L → L - j ≤ (ranks.filter (fun h => j < h)).length) :
    triangle L ≤ ranks.sum := triangle_le_sum_of_tail_counts ranks L tails
example (ranks : List Nat) (L : Nat)
    (tails : ∀ j, j < L → L - j ≤ (ranks.filter (fun h => j < h)).length) :
    L * (L + 1) ≤ 2 * ranks.sum := rank_sum_of_tail_counts ranks L tails
example (ranks : List Nat) (L : Nat)
    (tails : ∀ j, j ≤ L → L - j < (ranks.filter (fun h => j < h)).length) :
    (L + 1) * (L + 2) ≤ 2 * ranks.sum := rank_sum_of_strict_tail_counts ranks L tails

example (ranks : List Nat) :
    ∃ ordered : List Nat, ordered.Perm ranks ∧ ordered.Pairwise (fun a b => a ≤ b) :=
  ordered_perm ranks
example {left right : List Nat} (hp : left.Perm right) : left.sum = right.sum :=
  sum_eq_of_perm hp

example (H : Nat) : mass H [] = 0 := mass_nil H
example (H h : Nat) (ranks : List Nat) :
    mass H (h :: ranks) = 2 ^ (H - h) + mass H ranks := mass_cons H h ranks
example (H j : Nat) (ranks : List Nat) :
    mass H ranks = mass H (ranks.filter (fun h => h ≤ j)) +
    mass H (ranks.filter (fun h => j < h)) := mass_partition H j ranks
example (ranks : List Nat) (H j : Nat)
    (ordered : ranks.Pairwise (fun a b => a ≤ b))
    (below : mass H ranks < 2 ^ H) :
    2 ^ (H - j) ≤ 2 ^ (tailCount ranks j) * (2 ^ H - mass H ranks) :=
  tail_gap ranks H j ordered below
example (ranks : List Nat) (H L j : Nat)
    (ordered : ranks.Pairwise (fun a b => a ≤ b)) (below : mass H ranks < 2 ^ H)
    (hLH : L ≤ H) (hjL : j ≤ L)
    (near : 2 ^ H - 2 ^ (H - L) ≤ mass H ranks) :
    L - j ≤ tailCount ranks j := tail_count_lower ranks H L j ordered below hLH hjL near
example (ranks : List Nat) (H L j : Nat)
    (ordered : ranks.Pairwise (fun a b => a ≤ b)) (below : mass H ranks < 2 ^ H)
    (hLH : L ≤ H) (hjL : j ≤ L)
    (near : 2 ^ H - 2 ^ (H - L) < mass H ranks) :
    L - j < tailCount ranks j := tail_count_strict ranks H L j ordered below hLH hjL near

example (H : Nat) {left right : List Nat} (hp : left.Perm right) :
    mass H left = mass H right := mass_perm H hp
example (j : Nat) {left right : List Nat} (hp : left.Perm right) :
    tailCount left j = tailCount right j := tailCount_perm j hp
example (ranks : List Nat) (H L j : Nat)
    (below : mass H ranks < 2 ^ H) (hLH : L ≤ H) (hjL : j ≤ L)
    (near : 2 ^ H - 2 ^ (H - L) ≤ mass H ranks) :
    L - j ≤ tailCount ranks j := tail_count_lower_unordered ranks H L j below hLH hjL near
example (ranks : List Nat) (H L j : Nat)
    (below : mass H ranks < 2 ^ H) (hLH : L ≤ H) (hjL : j ≤ L)
    (near : 2 ^ H - 2 ^ (H - L) < mass H ranks) :
    L - j < tailCount ranks j := tail_count_strict_unordered ranks H L j below hLH hjL near
example (ranks : List Nat) (H L : Nat)
    (below : mass H ranks < 2 ^ H) (hLH : L ≤ H)
    (near : 2 ^ H - 2 ^ (H - L) ≤ mass H ranks) :
    L ≤ ranks.length ∧ L * (L + 1) ≤ 2 * ranks.sum :=
  dyadic_rank_budget ranks H L below hLH near
example (ranks : List Nat) (H L : Nat)
    (below : mass H ranks < 2 ^ H) (hLH : L ≤ H)
    (near : 2 ^ H - 2 ^ (H - L) < mass H ranks) :
    L + 1 ≤ ranks.length ∧ (L + 1) * (L + 2) ≤ 2 * ranks.sum :=
  dyadic_rank_budget_strict ranks H L below hLH near

#print axioms DyadicSubtreeCount.proper_divisor_gap
#print axioms DyadicSubtreeCount.gap_bound
#print axioms DyadicSubtreeCount.count_above_threshold
#print axioms DyadicSubtreeCount.fine_count
#print axioms DyadicRankF2f3.twice_triangle
#print axioms DyadicRankF2f3.pred_tail_count
#print axioms DyadicRankF2f3.pred_sum_add_count
#print axioms DyadicRankF2f3.triangle_le_sum_of_tail_counts
#print axioms DyadicRankF2f3.rank_sum_of_tail_counts
#print axioms DyadicRankF2f3.rank_sum_of_strict_tail_counts
#print axioms DyadicRankF2f3.ordered_perm
#print axioms DyadicRankF2f3.sum_eq_of_perm
#print axioms DyadicRankF2f3.mass_nil
#print axioms DyadicRankF2f3.mass_cons
#print axioms DyadicRankF2f3.mass_partition
#print axioms DyadicRankF2f3.tail_gap
#print axioms DyadicRankF2f3.tail_count_lower
#print axioms DyadicRankF2f3.tail_count_strict
#print axioms DyadicRankF2f3.mass_perm
#print axioms DyadicRankF2f3.tailCount_perm
#print axioms DyadicRankF2f3.tail_count_lower_unordered
#print axioms DyadicRankF2f3.tail_count_strict_unordered
#print axioms DyadicRankF2f3.dyadic_rank_budget
#print axioms DyadicRankF2f3.dyadic_rank_budget_strict
