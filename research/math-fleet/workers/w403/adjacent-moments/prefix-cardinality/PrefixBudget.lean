import CatalogRuns

namespace AdjacentMoments.RunMasks
open Finset
open scoped BigOperators

theorem minimum_distinct_sum (xs : List Nat) (k : Nat)
    (ordered : xs.Pairwise (· < ·)) (lower : ∀ i ∈ xs, k ≤ i) :
    k*xs.length + xs.length.choose 2 ≤ xs.sum := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    have start := lower x (by simp)
    have next := ih (k+1) tail (fun i hi => by have := head i hi; omega)
    calc
      k*(x::xs).length + (x::xs).length.choose 2 = k + ((k+1)*xs.length + xs.length.choose 2) := by
        simp only [List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, Nat.succ_eq_add_one]
        ring
      _ ≤ (x::xs).sum := by
        simpa only [List.sum_cons] using Nat.add_le_add start next

theorem filter_partition_totals (xs : List Nat) (k : Nat) :
    (xs.filter (fun i => decide (i<k))).sum +
      (xs.filter (fun i => decide (k ≤ i))).sum = xs.sum ∧
    (xs.filter (fun i => decide (i<k))).length +
      (xs.filter (fun i => decide (k ≤ i))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨sum, count⟩ := ih
    by_cases small : x<k
    · have large : ¬ k≤x := by omega
      simp [List.filter_cons, small, large] <;> omega
    · have large : k≤x := by omega
      simp [List.filter_cons, small, large] <;> omega

theorem rising_eq_ascFactorial (d n : Nat) :
    LeadingMoment.rising d n = d.ascFactorial n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [LeadingMoment.rising, Nat.ascFactorial_succ, ih, Nat.mul_comm]

/-- Only the exceptional support and the ordinary cardinality enter this necessary
condition. Every dyadic precision deriving from a common lower bound is valid. -/
theorem list_prefix_budget (S T : List Nat) (R : Nat)
    (orderedS : S.Pairwise (· < ·)) (orderedT : T.Pairwise (· < ·))
    (lowerT : ∀ i ∈ T, R ≤ i)
    (equal : LeadingMoment.moment 1 (weights S) =
      LeadingMoment.moment 3 (weights T)) :
    let k := 2*R+2
    let P := (List.range k).filter (fun j => (3*mask T).testBit j)
    let h := S.length-P.length
    P.length ≤ S.length ∧
      (2^R-1)*(S.length.factorial*2^(P.sum+k*h+h.choose 2)) <
        2^R*((3 : Nat).ascFactorial T.length*2^T.sum) := by
  classical
  let k := 2*R+2
  let P := (List.range k).filter (fun j => (3*mask T).testBit j)
  let low := S.filter (fun i => decide (i<k))
  let high := S.filter (fun i => decide (k ≤ i))
  have lowerS := ordinary_in_range S T R orderedS lowerT equal
  obtain ⟨a, ha⟩ := precision 1 R S ⟨1,rfl⟩ orderedS lowerS
  obtain ⟨b, hb⟩ := precision 3 R T ⟨2,rfl⟩ orderedT lowerT
  have sumEq : mask S+2^k*a=3*mask T+2^k*b := by
    dsimp [k]
    omega
  have reduced := congrArg (fun n => n % 2^k) sumEq
  simp only [Nat.add_mul_mod_self_left] at reduced
  have members (i : Nat) : i ∈ P ↔ i ∈ low := by
    simp only [P, low, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨small, bit⟩
      have atBit := congrArg (fun n : Nat => n.testBit i) reduced
      have same : (mask S).testBit i = (3*mask T).testBit i := by
        simpa [Nat.testBit_mod_two_pow, small] using atBit
      exact ⟨(testBit_mask_iff S orderedS i).mp (same.trans bit), small⟩
    · rintro ⟨member, small⟩
      have atBit := congrArg (fun n : Nat => n.testBit i) reduced
      have same : (mask S).testBit i = (3*mask T).testBit i := by
        simpa [Nat.testBit_mod_two_pow, small] using atBit
      exact ⟨small, same.symm.trans ((testBit_mask_iff S orderedS i).mpr member)⟩
  have pOrdered : P.Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have lowOrdered : low.Pairwise (· < ·) := List.Pairwise.filter _ orderedS
  have highOrdered : high.Pairwise (· < ·) := List.Pairwise.filter _ orderedS
  have forward := sorted_sublist_of_subset P low pOrdered lowOrdered
    (fun i hi => (members i).mp hi)
  have reverse := sorted_sublist_of_subset low P lowOrdered pOrdered
    (fun i hi => (members i).mpr hi)
  have same : P=low := sublist_eq_of_equal_length forward
    (Nat.le_antisymm forward.length_le reverse.length_le)
  obtain ⟨sum, count⟩ := filter_partition_totals S k
  change low.sum+high.sum=S.sum at sum
  change low.length+high.length=S.length at count
  rw [←same] at sum count
  have hcount : S.length-P.length=high.length := by omega
  have highLower : ∀ i ∈ high, k ≤ i := by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have minimal := minimum_distinct_sum high k highOrdered highLower
  have cost : P.sum+k*(S.length-P.length)+(S.length-P.length).choose 2 ≤ S.sum := by
    rw [hcount]
    omega
  have ordinaryPositive : ∀ w ∈ weights S, 1 ≤ w := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    exact Nat.two_pow_pos j
  have exceptionalLarge : ∀ w ∈ weights T, 2^R ≤ w := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    exact Nat.pow_le_pow_right (by decide : 0<2) (lowerT j hj)
  have lo := (LeadingMoment.twoSided 1 1 (by decide) (by decide)
    (weights S) ordinaryPositive).1
  have hi := (LeadingMoment.twoSided 3 (2^R) (by decide) (Nat.two_pow_pos R)
    (weights T) exceptionalLarge).2
  rw [weights_prod] at lo hi
  simp only [weights, List.length_map, rising_eq_ascFactorial,
    Nat.one_ascFactorial] at lo hi
  have pow := Nat.pow_le_pow_right (by decide : 0<2) cost
  have small := Nat.le_trans (Nat.mul_le_mul_left S.length.factorial pow) lo
  have scaled := Nat.mul_le_mul_left (2^R-1) small
  simp only [weights] at equal
  rw [equal] at scaled
  have prefixCount : P.length ≤ S.length := by
    calc
      P.length ≤ P.length + high.length := Nat.le_add_right _ _
      _ = S.length := count
  exact ⟨prefixCount, Nat.lt_of_le_of_lt scaled hi⟩

theorem catalog_prefix_budget (s t : Finset Nat) (R : Nat)
    (lower : ∀ i ∈ t, R ≤ i+1)
    (equal : (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) =
      ∑ I ∈ t.powerset, (3 : Nat).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) :
    let T := (t.sort (· ≤ ·)).map (fun i => i+1)
    let k := 2*R+2
    let P := (List.range k).filter (fun j => (3*(T.map (fun i => 2^i)).sum).testBit j)
    let h := s.card-P.length
    P.length ≤ s.card ∧
      (2^R-1)*(s.card.factorial*2^(P.sum+k*h+h.choose 2)) <
        2^R*((3 : Nat).ascFactorial t.card*2^T.sum) := by
  let shifted (u : Finset Nat) := (u.sort (· ≤ ·)).map (fun i => i+1)
  have ordered (u : Finset Nat) : (shifted u).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    exact (strict_of_nodup _ (u.pairwise_sort (· ≤ ·)) (u.sort_nodup (· ≤ ·))).imp
      (by intro a b h; omega)
  have lowerT : ∀ i ∈ shifted t, R ≤ i := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact lower j ((Finset.mem_sort (· ≤ ·)).mp hj)
  have ordinary := powerset_eq_moment (s.sort (· ≤ ·)) 1 (s.sort_nodup (· ≤ ·))
  have exceptional := powerset_eq_moment (t.sort (· ≤ ·)) 3 (t.sort_nodup (· ≤ ·))
  simp only [Finset.sort_toFinset, Nat.one_ascFactorial] at ordinary exceptional
  have necessary := list_prefix_budget (shifted s) (shifted t) R (ordered s)
    (ordered t) lowerT (ordinary.symm.trans (equal.trans exceptional))
  simpa only [shifted, mask, List.length_map, Finset.length_sort] using necessary

#print axioms minimum_distinct_sum
#print axioms list_prefix_budget
#print axioms catalog_prefix_budget
end AdjacentMoments.RunMasks
