import Mathlib
import SeparatedTheorem

namespace AdjacentMoments.RunMasks
open Finset
open scoped BigOperators

/-- Every nonempty run contributes its first exponent to the source. -/
theorem start_mem_source (rs : List (Nat × Nat))
    (positive : ∀ p ∈ rs, 0 < p.2) {p : Nat × Nat} (hp : p ∈ rs) :
    p.1 ∈ source rs := by
  apply List.mem_flatMap.mpr
  refine ⟨p, hp, (mem_run _ _ _).mpr ?_⟩
  have := positive p hp
  exact ⟨Nat.le_refl _, by omega⟩

/-- A strictly increasing finite support without a single missing exponent
between two present exponents is a union of separated runs. -/
theorem exists_separated_runs (xs : List Nat) (sorted : xs.Pairwise (· < ·))
    (filled : ∀ i, i ∈ xs → i+2 ∈ xs → i+1 ∈ xs) :
    ∃ rs : List (Nat × Nat), Separated rs ∧
      (∀ p ∈ rs, 0 < p.2) ∧ source rs = xs := by
  induction xs with
  | nil =>
    exact ⟨[], by simp [Separated], by simp, rfl⟩
  | cons x xs ih =>
    obtain ⟨first, sortedTail⟩ := List.pairwise_cons.mp sorted
    have filledTail : ∀ i, i ∈ xs → i+2 ∈ xs → i+1 ∈ xs := by
      intro i hi hj
      have h := filled i (List.mem_cons_of_mem _ hi) (List.mem_cons_of_mem _ hj)
      rcases List.mem_cons.mp h with e | h
      · have := first i hi
        omega
      · exact h
    obtain ⟨rs, separated, positive, sourceEq⟩ := ih sortedTail filledTail
    cases rs with
    | nil =>
      have empty : xs = [] := sourceEq.symm
      subst xs
      refine ⟨[(x, 1)], by simp [Separated], ?_, ?_⟩
      · simp
      · rfl
    | cons p rest =>
      obtain ⟨y, n⟩ := p
      have hn : 0 < n := positive (y, n) (by simp)
      cases n with
      | zero => omega
      | succ n =>
        have sourceEq' : y :: (run (y+1) n ++ source rest) = xs := sourceEq
        have hy : y ∈ xs := by rw [← sourceEq']; simp
        have hxy : x < y := first y hy
        have headSorted : (y :: (run (y+1) n ++ source rest)).Pairwise (· < ·) := by
          simpa only [sourceEq'] using sortedTail
        have headLower : ∀ j ∈ xs, y ≤ j := by
          intro j hj
          rw [← sourceEq'] at hj
          rcases List.mem_cons.mp hj with e | hj
          · omega
          · exact Nat.le_of_lt ((List.pairwise_cons.mp headSorted).1 j hj)
        obtain ⟨firstRun, restSeparated⟩ := List.pairwise_cons.mp separated
        by_cases adjacent : x+1 = y
        · refine ⟨(x, n+2) :: rest, ?_, ?_, ?_⟩
          · apply List.pairwise_cons.mpr
            refine ⟨?_, restSeparated⟩
            intro q hq
            have bound := firstRun q hq
            change y+(n+1)+2 ≤ q.1 at bound
            change x+(n+2)+2 ≤ q.1
            omega
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · simp
            · exact positive q (List.mem_cons_of_mem _ hq)
          · change x :: (run (x+1) (n+1) ++ source rest) = x :: xs
            rw [adjacent]
            exact congrArg (List.cons x) sourceEq'
        · have gap : x+3 ≤ y := by
            by_contra small
            have e : y = x+2 := by omega
            have between := filled x (by simp)
              (List.mem_cons_of_mem _ (e ▸ hy))
            rcases List.mem_cons.mp between with e' | between
            · omega
            · have := headLower (x+1) between
              omega
          refine ⟨(x, 1) :: (y, n+1) :: rest, ?_, ?_, ?_⟩
          · apply List.pairwise_cons.mpr
            refine ⟨?_, separated⟩
            intro q hq
            have hqSource := start_mem_source ((y, n+1) :: rest) positive hq
            have hqTail : q.1 ∈ xs := sourceEq ▸ hqSource
            have := headLower q.1 hqTail
            change x+1+2 ≤ q.1
            omega
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · simp
            · exact positive q hq
          · change x :: source ((y, n+1) :: rest) = x :: xs
            exact congrArg (List.cons x) sourceEq

theorem image_length_at_least_two (a n : Nat) (positive : 0 < n) :
    2 ≤ (image a n).length := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simp [image]
    | succ n => simp [image, run_length]

/-- Three source bits and at most three expanded bits force one length-three run. -/
theorem three_runs_single (rs : List (Nat × Nat))
    (positive : ∀ p ∈ rs, 0 < p.2)
    (three : (source rs).length = 3) (small : (expanded rs).length ≤ 3) :
    ∃ a, rs = [(a, 3)] := by
  cases rs with
  | nil => simp [source] at three
  | cons p rest =>
    cases rest with
    | nil =>
      obtain ⟨a, n⟩ := p
      have hn : n = 3 := by simpa [source, run_length] using three
      subst n
      exact ⟨a, rfl⟩
    | cons q rest =>
      have hp := image_length_at_least_two p.1 p.2 (positive p (by simp))
      have hq := image_length_at_least_two q.1 q.2 (positive q (by simp))
      simp only [expanded, List.flatMap_cons, List.length_append] at small
      omega

theorem sublist_eq_of_equal_length {xs ys : List Nat} (sub : xs.Sublist ys)
    (same : xs.length = ys.length) : xs = ys := by
  revert same
  induction sub with
  | slnil =>
    intro _
    rfl
  | cons x sub ih =>
    intro same
    have := sub.length_le
    simp only [List.length_cons] at same
    omega
  | cons_cons x sub ih =>
    intro same
    exact congrArg (List.cons x) (ih (Nat.succ.inj same))

/-- The two forced triples have the same constant, linear and quadratic terms. -/
theorem three_run_difference (a : Nat) :
    LeadingMoment.moment 1 (weights (expanded [(a, 3)])) + 96 * (2^a)^3 =
      LeadingMoment.moment 3 (weights (source [(a, 3)])) := by
  simp [expanded, source, weights, image, run, LeadingMoment.moment, Nat.pow_add]
  ring

theorem three_larger_support (S T : List Nat) (three : T.length = 3)
    (atLeastFour : 4 ≤ S.length) (ordinaryPositive : ∀ x ∈ S, 1 ≤ x)
    (exceptionalLarge : ∀ x ∈ T, 4 ≤ x) (product : 8*T.prod ≤ S.prod) :
    LeadingMoment.moment 3 T < LeadingMoment.moment 1 S := by
  have lower := (LeadingMoment.twoSided 1 1 (by decide) (by decide) S ordinaryPositive).1
  have upper := (LeadingMoment.twoSided 3 4 (by decide) (by decide) T exceptionalLarge).2
  have factorial : 24 ≤ LeadingMoment.rising 1 S.length := by
    simpa [LeadingMoment.rising] using
      (RunLeading.factorial_le atLeastFour : LeadingMoment.rising 1 4 ≤ _)
  have scaled := Nat.le_trans (Nat.mul_le_mul factorial product) lower
  simp only [three, LeadingMoment.rising] at upper
  omega

/-- The three-element case admits every possible ordinary support. -/
theorem separated_three_no_collision (rs : List (Nat × Nat)) (S : List Nat) (R : Nat)
    (sep : Separated rs) (positive : ∀ p ∈ rs, 0 < p.2)
    (hs : S.Pairwise (· < ·)) (hr2 : 2 ≤ R)
    (hr : ∀ j ∈ source rs, R ≤ j ∧ j < 2*R)
    (three : (source rs).length = 3) :
    LeadingMoment.moment 1 (weights S) ≠ LeadingMoment.moment 3 (weights (source rs)) := by
  intro equal
  have ht := source_sorted sep
  have hT := fun i hi => (hr i hi).1
  have hS := ordinary_in_range S (source rs) R hs hT equal
  obtain ⟨a, ha⟩ := precision 1 R S ⟨1, rfl⟩ hs hS
  obtain ⟨b, hb⟩ := precision 3 R (source rs) ⟨2, rfl⟩ ht hT
  have sumEq : mask S + 2^(2*R+2)*a =
      3*mask (source rs) + 2^(2*R+2)*b := by omega
  have reduced := congrArg (fun n => n % 2^(2*R+2)) sumEq
  simp only [Nat.add_mul_mod_self_left] at reduced
  obtain ⟨hmasks, hlen, hexp⟩ := all_runs rs
  rw [← hmasks] at reduced
  have subset := prefix_subset (expanded rs) S (expanded_sorted sep) hs (2*R+2)
    reduced.symm (expanded_within (fun j hj => (hr j hj).2))
  have sublist := sorted_sublist_of_subset (expanded rs) S (expanded_sorted sep) hs subset
  have card := Nat.le_trans hlen sublist.length_le
  have sum := Nat.le_trans hexp (sublist_sum sublist)
  have product : 8 * (weights (source rs)).prod ≤ (weights S).prod := by
    rw [weights_prod, weights_prod, show 8 = 2^3 by decide, ← Nat.pow_add]
    have powers := Nat.pow_le_pow_right (by decide : 0 < 2) sum
    simpa only [three, Nat.add_comm] using powers
  have h4 : ∀ x ∈ weights (source rs), 4 ≤ x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_trans hr2 (hT j hj))
  by_cases large : 4 ≤ S.length
  · have h1 : ∀ x ∈ weights S, 1 ≤ x := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact Nat.two_pow_pos j
    have stronger := three_larger_support (weights S) (weights (source rs))
      (by simpa [weights] using three) (by simpa [weights] using large) h1 h4 product
    omega
  · have sameSize : S.length = 3 := by omega
    have expandedSmall : (expanded rs).length ≤ 3 := by
      simpa only [sameSize] using sublist.length_le
    obtain ⟨c, rfl⟩ := three_runs_single rs positive three expandedSmall
    have exactSupport : expanded [(c, 3)] = S :=
      sublist_eq_of_equal_length sublist (by omega)
    rw [← exactSupport] at equal
    have difference := three_run_difference c
    have positiveDifference : 0 < 96 * (2^c)^3 := by positivity
    omega

theorem strict_of_nodup (xs : List Nat) (ordered : xs.Pairwise (· ≤ ·))
    (distinct : xs.Nodup) : xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp ordered
    obtain ⟨absent, distinctTail⟩ := List.nodup_cons.mp distinct
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih tail distinctTail⟩
    intro y hy
    have lower := first y hy
    have different : x ≠ y := by
      intro e
      subst y
      exact absent hy
    omega

/-- The actual catalog sum obeys the same insertion rule as the list moment. -/
theorem powerset_insert {P : Finset Nat} {a : Nat} (ha : a ∉ P) (b : Nat) :
    (∑ I ∈ (insert a P).powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
      (∑ I ∈ P.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) +
      b * 2^(a+1) *
        (∑ I ∈ P.powerset, (b+1).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) := by
  rw [Finset.sum_powerset_insert ha]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hi : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
  rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi,
    Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
  ring

theorem powerset_eq_moment (xs : List Nat) (b : Nat) (distinct : xs.Nodup) :
    (∑ I ∈ xs.toFinset.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)) =
      LeadingMoment.moment b (weights (xs.map (fun i => i+1))) := by
  induction xs generalizing b with
  | nil => simp [weights, LeadingMoment.moment]
  | cons a xs ih =>
    obtain ⟨absent, distinctTail⟩ := List.nodup_cons.mp distinct
    have ha : a ∉ xs.toFinset := by simpa using absent
    rw [List.toFinset_cons, powerset_insert ha]
    change _ = LeadingMoment.moment b (weights (xs.map (fun i => i+1))) +
      b * 2^(a+1) * LeadingMoment.moment (b+1) (weights (xs.map (fun i => i+1)))
    rw [ih b distinctTail, ih (b+1) distinctTail]

/-- The ordinary support has no size, height or parity restriction. The odd
exceptional support may contain arbitrarily many arbitrarily long runs. -/
theorem catalog_separated_family (s t : Finset Nat) (r : Nat) (positive : 1 ≤ r)
    (window : ∀ i ∈ t, r ≤ i ∧ i ≤ 2*r)
    (filled : ∀ i, i ∈ t → i+2 ∈ t → i+1 ∈ t)
    (odd : Odd t.card) (nontrivial : 3 ≤ t.card) :
    (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ t.powerset, (3 : Nat).ascFactorial I.card * ∏ i ∈ I, 2^(i+1) := by
  have sorted (u : Finset Nat) : (u.sort (· ≤ ·)).Pairwise (· < ·) :=
    strict_of_nodup _ (u.pairwise_sort (· ≤ ·)) (u.sort_nodup (· ≤ ·))
  have shiftedSorted (u : Finset Nat) :
      ((u.sort (· ≤ ·)).map (fun i => i+1)).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    exact (sorted u).imp (by intro a b h; omega)
  have shiftedFilled : ∀ j, j ∈ (t.sort (· ≤ ·)).map (fun i => i+1) →
      j+2 ∈ (t.sort (· ≤ ·)).map (fun i => i+1) →
      j+1 ∈ (t.sort (· ≤ ·)).map (fun i => i+1) := by
    intro j hj hk
    obtain ⟨a, ha, ea⟩ := List.mem_map.mp hj
    obtain ⟨b, hb, eb⟩ := List.mem_map.mp hk
    have hab : b = a+2 := by omega
    have ha' : a ∈ t := (Finset.mem_sort (· ≤ ·)).mp ha
    have hb' : a+2 ∈ t := by
      simpa only [hab] using (Finset.mem_sort (· ≤ ·)).mp hb
    have middle := filled a ha' hb'
    apply List.mem_map.mpr
    exact ⟨a+1, (Finset.mem_sort (· ≤ ·)).mpr middle, by omega⟩
  obtain ⟨rs, separated, positiveRuns, sourceEq⟩ :=
    exists_separated_runs _ (shiftedSorted t) shiftedFilled
  have inWindow : ∀ j ∈ source rs, r+1 ≤ j ∧ j < 2*(r+1) := by
    intro j hj
    rw [sourceEq] at hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have := window i ((Finset.mem_sort (· ≤ ·)).mp hi)
    omega
  have noCollision : LeadingMoment.moment 1
      (weights ((s.sort (· ≤ ·)).map (fun i => i+1))) ≠
      LeadingMoment.moment 3 (weights (source rs)) := by
    by_cases three : t.card = 3
    · apply separated_three_no_collision rs _ (r+1) separated positiveRuns
        (shiftedSorted s) (by omega) inWindow
      simpa only [sourceEq, List.length_map, Finset.length_sort] using three
    · have large : 5 ≤ t.card := by
        obtain ⟨k, hk⟩ := odd
        omega
      apply separated_no_collision rs _ (r+1) separated (shiftedSorted s)
        (by omega) inWindow
      simpa only [sourceEq, List.length_map, Finset.length_sort] using large
  intro collision
  apply noCollision
  rw [sourceEq]
  have ordinary := powerset_eq_moment (s.sort (· ≤ ·)) 1 (s.sort_nodup (· ≤ ·))
  have exceptional := powerset_eq_moment (t.sort (· ≤ ·)) 3 (t.sort_nodup (· ≤ ·))
  simp only [Finset.sort_toFinset, Nat.one_ascFactorial] at ordinary exceptional
  exact ordinary.symm.trans (collision.trans exceptional)

#print axioms separated_three_no_collision
#print axioms exists_separated_runs
#print axioms powerset_eq_moment
#print axioms catalog_separated_family
end AdjacentMoments.RunMasks
