import CatalogRuns

namespace AdjacentMoments.RunMasks
open Finset
open scoped BigOperators

/-- A singleton run needs one missing exponent after it. Longer runs need two. -/
def WeakSeparated (rs : List (Nat × Nat)) : Prop :=
  rs.Pairwise (fun p q => p.1+p.2+(if p.2 = 1 then 1 else 2) ≤ q.1)

theorem weak_image_range (s n j : Nat) (h : j ∈ image s n) :
    s ≤ j ∧ j < s+n+(if n = 1 then 1 else 2) := by
  by_cases singleton : n = 1
  · subst n
    change j ∈ [s,s+1] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    change s ≤ j ∧ j < s+1+1
    rcases h with first | second <;> omega
  · simpa only [if_neg singleton] using (image_range s n j h).2

theorem weak_build_increasing (rs : List (Nat × Nat)) (sep : WeakSeparated rs)
    (F : Nat → Nat → List Nat)
    (inc : ∀ s n, (F s n).Pairwise (· < ·))
    (bound : ∀ s n j, j ∈ F s n → s ≤ j ∧
      j < s+n+(if n = 1 then 1 else 2)) :
    (rs.flatMap (fun p => F p.1 p.2)).Pairwise (· < ·) := by
  induction rs with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sep
    apply List.pairwise_append.mpr
    refine ⟨inc _ _, ih tail, ?_⟩
    intro i hi j hj
    obtain ⟨q, hq, hj⟩ := List.mem_flatMap.mp hj
    have := first q hq
    have := (bound _ _ j hj).1
    have := (bound _ _ i hi).2
    omega

theorem weak_source_sorted {rs : List (Nat × Nat)} (sep : WeakSeparated rs) :
    (source rs).Pairwise (· < ·) := by
  exact weak_build_increasing rs sep run increasing_run (fun s n j h => by
    obtain ⟨lower, upper⟩ := (mem_run s n j).mp h
    omega)

theorem weak_expanded_sorted {rs : List (Nat × Nat)} (sep : WeakSeparated rs) :
    (expanded rs).Pairwise (· < ·) :=
  weak_build_increasing rs sep image increasing_image weak_image_range

/-- The precise obstruction to disjoint expanded runs is the pattern 1101. -/
theorem exists_weak_runs (xs : List Nat) (sorted : xs.Pairwise (· < ·))
    (filled : ∀ i, i ∈ xs → i+1 ∈ xs → i+3 ∈ xs → i+2 ∈ xs) :
    ∃ rs : List (Nat × Nat), WeakSeparated rs ∧
      (∀ p ∈ rs, 0 < p.2) ∧ source rs = xs := by
  induction xs with
  | nil =>
    exact ⟨[], by simp [WeakSeparated], by simp, rfl⟩
  | cons x xs ih =>
    obtain ⟨first, sortedTail⟩ := List.pairwise_cons.mp sorted
    have filledTail : ∀ i, i ∈ xs → i+1 ∈ xs → i+3 ∈ xs → i+2 ∈ xs := by
      intro i hi hi1 hi3
      have h := filled i (List.mem_cons_of_mem _ hi)
        (List.mem_cons_of_mem _ hi1) (List.mem_cons_of_mem _ hi3)
      rcases List.mem_cons.mp h with e | h
      · have := first i hi
        omega
      · exact h
    obtain ⟨rs, separated, positive, sourceEq⟩ := ih sortedTail filledTail
    cases rs with
    | nil =>
      have empty : xs = [] := sourceEq.symm
      subst xs
      refine ⟨[(x, 1)], by simp [WeakSeparated], ?_, ?_⟩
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
            by_cases singleton : n = 0
            · subst n
              change y+1+1 ≤ q.1 at bound
              change x+2+2 ≤ q.1
              have different : q.1 ≠ x+3 := by
                intro eq
                have h3 : x+3 ∈ x :: xs := by
                  apply List.mem_cons_of_mem
                  rw [← sourceEq]
                  have member := start_mem_source ((y, 1) :: rest) positive
                    (List.mem_cons_of_mem _ hq)
                  simpa only [eq] using member
                have h1 : x+1 ∈ x :: xs := by
                  apply List.mem_cons_of_mem
                  simpa only [adjacent] using hy
                have middle := filled x (by simp) h1 h3
                rcases List.mem_cons.mp middle with eq | middle
                · omega
                · rw [← sourceEq'] at middle
                  simp only [run, List.nil_append, List.mem_cons] at middle
                  rcases middle with eq | middle
                  · omega
                  · obtain ⟨p, hp, member⟩ := List.mem_flatMap.mp middle
                    have lower := firstRun p hp
                    change y+1+1 ≤ p.1 at lower
                    have := ((mem_run p.1 p.2 (x+2)).mp member).1
                    omega
              omega
            · have oldLong : n+1 ≠ 1 := by omega
              have newLong : n+2 ≠ 1 := by omega
              change y+(n+1)+(if n+1 = 1 then 1 else 2) ≤ q.1 at bound
              simp only [if_neg oldLong] at bound
              change x+(n+2)+(if n+2 = 1 then 1 else 2) ≤ q.1
              simp only [if_neg newLong]
              omega
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · simp
            · exact positive q (List.mem_cons_of_mem _ hq)
          · change x :: (run (x+1) (n+1) ++ source rest) = x :: xs
            rw [adjacent]
            exact congrArg (List.cons x) sourceEq'
        · refine ⟨(x, 1) :: (y, n+1) :: rest, ?_, ?_, ?_⟩
          · apply List.pairwise_cons.mpr
            refine ⟨?_, separated⟩
            intro q hq
            have member := start_mem_source ((y, n+1) :: rest) positive hq
            have inTail : q.1 ∈ xs := sourceEq ▸ member
            have := headLower q.1 inTail
            change x+1+1 ≤ q.1
            omega
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq
            · simp
            · exact positive q hq
          · change x :: source ((y, n+1) :: rest) = x :: xs
            exact congrArg (List.cons x) sourceEq

theorem weak_three_no_collision (rs : List (Nat × Nat)) (S : List Nat) (R : Nat)
    (sep : WeakSeparated rs) (positive : ∀ p ∈ rs, 0 < p.2)
    (hs : S.Pairwise (· < ·)) (hr2 : 2 ≤ R)
    (hr : ∀ j ∈ source rs, R ≤ j ∧ j < 2*R)
    (three : (source rs).length = 3) :
    LeadingMoment.moment 1 (weights S) ≠ LeadingMoment.moment 3 (weights (source rs)) := by
  intro equal
  have ht := weak_source_sorted sep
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
  have subset := prefix_subset (expanded rs) S (weak_expanded_sorted sep) hs (2*R+2)
    reduced.symm (expanded_within (fun j hj => (hr j hj).2))
  have sublist := sorted_sublist_of_subset (expanded rs) S (weak_expanded_sorted sep) hs subset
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

theorem weak_no_collision (rs : List (Nat × Nat)) (S : List Nat) (R : Nat)
    (sep : WeakSeparated rs) (hs : S.Pairwise (· < ·)) (hr2 : 2≤R)
    (hr : ∀ j∈source rs,R≤j ∧ j<2*R) (hm : 5≤(source rs).length) :
    LeadingMoment.moment 1 (weights S) ≠ LeadingMoment.moment 3 (weights (source rs)) := by
  intro equal
  have ht := weak_source_sorted sep
  have hT := fun i hi => (hr i hi).1
  have hS := ordinary_in_range S (source rs) R hs hT equal
  obtain ⟨a,ha⟩ := precision 1 R S ⟨1,rfl⟩ hs hS
  obtain ⟨b,hb⟩ := precision 3 R (source rs) ⟨2,rfl⟩ ht hT
  have sumEq : mask S+2^(2*R+2)*a=3*mask (source rs)+2^(2*R+2)*b := by omega
  have reduced := congrArg (fun n => n % 2^(2*R+2)) sumEq
  simp only [Nat.add_mul_mod_self_left] at reduced
  obtain ⟨hmasks,hlen,hexp⟩ := all_runs rs
  rw [←hmasks] at reduced
  have subset := prefix_subset (expanded rs) S (weak_expanded_sorted sep) hs (2*R+2) reduced.symm
    (expanded_within (fun j hj => (hr j hj).2))
  have sublist := sorted_sublist_of_subset (expanded rs) S (weak_expanded_sorted sep) hs subset
  have card := Nat.le_trans hlen sublist.length_le
  have sum := Nat.le_trans hexp (sublist_sum sublist)
  have product : 2^(weights (source rs)).length*(weights (source rs)).prod ≤ (weights S).prod := by
    rw [weights_prod,weights_prod,←Nat.pow_add]
    simpa [weights,Nat.add_comm] using Nat.pow_le_pow_right (by decide : 0<2) sum
  have h4 : ∀ x∈weights (source rs),4≤x := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_trans hr2 (hT j hj))
  have gt := RunLeading.no_equal_moments _ _ h4 (by simpa [weights] using hm)
    (by simpa [weights] using card) product
  omega
/-- The exceptional pattern 1101 is excluded in the narrow range. Exact low
binary digits force an extra ordinary exponent beyond the quadratic precision. -/
theorem gap_triple_narrow (S : List Nat) (R : Nat) (hs : S.Pairwise (· < ·))
    (large : 4 ≤ R) :
    LeadingMoment.moment 1 (weights S) ≠
      LeadingMoment.moment 3 (weights [R, R+1, R+3]) := by
  classical
  let T := [R, R+1, R+3]
  let P := [R, R+5]
  have ht : T.Pairwise (· < ·) := by simp [T]
  have hp : P.Pairwise (· < ·) := by simp [P]
  have lowerT : ∀ j ∈ T, R ≤ j := by
    intro j hj
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  have maskEq : 3*mask T = mask P := by
    simp [T, P, mask, Nat.pow_add]
    omega
  have pWindow : ∀ j ∈ P, j < 2*R+2 := by
    intro j hj
    simp only [P, List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  intro equal
  change LeadingMoment.moment 1 (weights S) =
    LeadingMoment.moment 3 (weights T) at equal
  have lowerS := ordinary_in_range S T R hs lowerT equal
  obtain ⟨a, ha⟩ := precision 1 R S ⟨1, rfl⟩ hs lowerS
  obtain ⟨b, hb⟩ := precision 3 R T ⟨2, rfl⟩ ht lowerT
  have sumEq : mask S+2^(2*R+2)*a = 3*mask T+2^(2*R+2)*b := by omega
  have reduced := congrArg (fun n => n % 2^(2*R+2)) sumEq
  simp only [Nat.add_mul_mod_self_left] at reduced
  rw [maskEq] at reduced
  have subset := prefix_subset P S hp hs (2*R+2) reduced.symm pWindow
  have sublist := sorted_sublist_of_subset P S hp hs subset
  let M := 2^R
  have positive : 0 < M := Nat.two_pow_pos R
  have pValue : LeadingMoment.moment 1 (weights P) = 1+33*M+64*M*M := by
    simp [P, weights, LeadingMoment.moment, Nat.pow_add, M]
    ring
  have tValue : LeadingMoment.moment 3 (weights T) =
      1+33*M+312*M*M+960*M*M*M := by
    simp [T, weights, LeadingMoment.moment, Nat.pow_add, M]
    ring
  have different : S ≠ P := by
    intro same
    rw [same, pValue, tValue] at equal
    have positiveSquare : 0 < 248*M*M := by positivity
    have difference : (1+33*M+64*M*M)+248*M*M+960*M*M*M =
        1+33*M+312*M*M+960*M*M*M := by ring
    omega
  have extra : ∃ j, j ∈ S ∧ j ∉ P := by
    by_contra none
    have back : ∀ j ∈ S, j ∈ P := by
      intro j hj
      by_contra absent
      exact none ⟨j, hj, absent⟩
    have reverse := sorted_sublist_of_subset S P hs hp back
    exact different (sublist_eq_of_equal_length reverse
      (Nat.le_antisymm reverse.length_le sublist.length_le))
  obtain ⟨j, hj, absent⟩ := extra
  have high : 2*R+2 ≤ j := by
    by_contra low
    have low : j < 2*R+2 := by omega
    apply absent
    apply (testBit_mask_iff P hp j).mp
    have bit := congrArg (fun n : Nat => n.testBit j) reduced
    simpa [Nat.testBit_mod_two_pow, low, (testBit_mask_iff S hs j).mpr hj]
      using bit.symm
  let U := [R, R+5, j]
  have hu : U.Pairwise (· < ·) := by
    simp [U]
    omega
  have included : ∀ i ∈ U, i ∈ S := by
    intro i hi
    simp only [U, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with first | second | third
    · simpa only [first] using (subset R (by simp [P]))
    · simpa only [second] using (subset (R+5) (by simp [P]))
    · simpa only [third] using hj
  have threeSublist := sorted_sublist_of_subset U S hu hs included
  have cardinal : 3 ≤ (weights S).length := by
    have := threeSublist.length_le
    simpa [U, weights] using this
  have sumBound : T.sum+4 ≤ S.sum := by
    have sum := sublist_sum threeSublist
    simp only [U, T, List.sum_cons, List.sum_nil] at sum ⊢
    omega
  have product : 16*(weights T).prod ≤ (weights S).prod := by
    rw [weights_prod, weights_prod, show 16 = 2^4 by decide, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ordinaryPositive : ∀ x ∈ weights S, 1 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact Nat.two_pow_pos i
  have exceptionalLarge : ∀ x ∈ weights T, 4 ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have indexBound : 2 ≤ i := by
      have bound := lowerT i hi
      omega
    change 2^2 ≤ 2^i
    exact Nat.pow_le_pow_right (by decide : 0 < 2) indexBound
  have lower := (LeadingMoment.twoSided 1 1 (by decide) (by decide)
    (weights S) ordinaryPositive).1
  have upper := (LeadingMoment.twoSided 3 4 (by decide) (by decide)
    (weights T) exceptionalLarge).2
  have factorial : 6 ≤ LeadingMoment.rising 1 (weights S).length := by
    simpa [LeadingMoment.rising] using
      (RunLeading.factorial_le cardinal : LeadingMoment.rising 1 3 ≤ _)
  have scaled := Nat.le_trans (Nat.mul_le_mul factorial product) lower
  have three : (weights T).length = 3 := by simp [weights, T]
  simp only [three, LeadingMoment.rising] at upper
  omega

/-- The same product bound applies when singleton runs have only one missing
exponent after them. The excluded local pattern is exactly 1101. -/
theorem catalog_weak_family (s t : Finset Nat) (r : Nat) (positive : 1 ≤ r)
    (window : ∀ i ∈ t, r ≤ i ∧ i ≤ 2*r)
    (filled : ∀ i, i ∈ t → i+1 ∈ t → i+3 ∈ t → i+2 ∈ t)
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
      j+1 ∈ (t.sort (· ≤ ·)).map (fun i => i+1) →
      j+3 ∈ (t.sort (· ≤ ·)).map (fun i => i+1) →
      j+2 ∈ (t.sort (· ≤ ·)).map (fun i => i+1) := by
    intro j hj hj1 hj3
    obtain ⟨a, ha, ea⟩ := List.mem_map.mp hj
    obtain ⟨b, hb, eb⟩ := List.mem_map.mp hj1
    obtain ⟨c, hc, ec⟩ := List.mem_map.mp hj3
    have eb' : b = a+1 := by omega
    have ec' : c = a+3 := by omega
    have ha' : a ∈ t := (Finset.mem_sort (· ≤ ·)).mp ha
    have hb' : a+1 ∈ t := by
      simpa only [eb'] using (Finset.mem_sort (· ≤ ·)).mp hb
    have hc' : a+3 ∈ t := by
      simpa only [ec'] using (Finset.mem_sort (· ≤ ·)).mp hc
    have middle := filled a ha' hb' hc'
    exact List.mem_map.mpr
      ⟨a+2, (Finset.mem_sort (· ≤ ·)).mpr middle, by omega⟩
  obtain ⟨rs, separated, positiveRuns, sourceEq⟩ :=
    exists_weak_runs _ (shiftedSorted t) shiftedFilled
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
    · apply weak_three_no_collision rs _ (r+1) separated positiveRuns
        (shiftedSorted s) (by omega) inWindow
      simpa only [sourceEq, List.length_map, Finset.length_sort] using three
    · have large : 5 ≤ t.card := by
        obtain ⟨k, hk⟩ := odd
        omega
      apply weak_no_collision rs _ (r+1) separated (shiftedSorted s)
        (by omega) inWindow
      simpa only [sourceEq, List.length_map, Finset.length_sort] using large
  intro collision
  apply noCollision
  rw [sourceEq]
  have ordinary := powerset_eq_moment (s.sort (· ≤ ·)) 1 (s.sort_nodup (· ≤ ·))
  have exceptional := powerset_eq_moment (t.sort (· ≤ ·)) 3 (t.sort_nodup (· ≤ ·))
  simp only [Finset.sort_toFinset, Nat.one_ascFactorial] at ordinary exceptional
  exact ordinary.symm.trans (collision.trans exceptional)

theorem catalog_gap_triple_narrow (s : Finset Nat) (u : Nat) (large : 3 ≤ u) :
    (∑ I ∈ s.powerset, I.card.factorial * ∏ i ∈ I, 2^(i+1)) ≠
      ∑ I ∈ ({u,u+1,u+3} : Finset Nat).powerset,
        (3 : Nat).ascFactorial I.card * ∏ i ∈ I, 2^(i+1) := by
  have sorted : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
    strict_of_nodup _ (s.pairwise_sort (· ≤ ·)) (s.sort_nodup (· ≤ ·))
  have shiftedSorted :
      ((s.sort (· ≤ ·)).map (fun i => i+1)).Pairwise (· < ·) := by
    apply List.pairwise_map.mpr
    exact sorted.imp (by intro a b h; omega)
  have distinct : ([u,u+1,u+3] : List Nat).Nodup := by simp
  have ordinary := powerset_eq_moment (s.sort (· ≤ ·)) 1 (s.sort_nodup (· ≤ ·))
  have exceptional := powerset_eq_moment [u,u+1,u+3] 3 distinct
  simp only [Finset.sort_toFinset, Nat.one_ascFactorial] at ordinary
  have values : ([u,u+1,u+3] : List Nat).toFinset = {u,u+1,u+3} := by simp
  rw [values] at exceptional
  have exponents : ([u,u+1,u+3] : List Nat).map (fun i => i+1) =
      [u+1,(u+1)+1,(u+1)+3] := by simp [Nat.add_assoc]
  rw [exponents] at exceptional
  intro collision
  exact gap_triple_narrow _ (u+1) shiftedSorted (by omega)
    (ordinary.symm.trans (collision.trans exceptional))

#print axioms exists_weak_runs
#print axioms catalog_weak_family
#print axioms gap_triple_narrow
#print axioms catalog_gap_triple_narrow
end AdjacentMoments.RunMasks
