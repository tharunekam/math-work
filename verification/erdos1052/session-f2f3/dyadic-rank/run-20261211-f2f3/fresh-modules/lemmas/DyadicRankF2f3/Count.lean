import lemmas.DyadicRankF2f3.Gap

/- Finite dyadic rank counts, using W154's unchanged aligned-coin gap bound.
   Original mathematical argument: W154, DYADIC-SUBTREE-TAIL.md.
   Formal adaptation: sess-20261211-2242-f2f3. -/

namespace DyadicRankF2f3

def mass (H : Nat) (ranks : List Nat) : Nat :=
  (ranks.map (fun h => 2 ^ (H - h))).sum

def tailCount (ranks : List Nat) (j : Nat) : Nat :=
  (ranks.filter (fun h => j < h)).length

@[simp] theorem mass_nil (H : Nat) : mass H [] = 0 := rfl

@[simp] theorem mass_cons (H h : Nat) (ranks : List Nat) :
    mass H (h :: ranks) = 2 ^ (H - h) + mass H ranks := rfl

private theorem dvd_mass (d H : Nat) (ranks : List Nat)
    (aligned : ∀ h ∈ ranks, d ∣ 2 ^ (H - h)) : d ∣ mass H ranks := by
  induction ranks with
  | nil => exact Nat.dvd_zero d
  | cons h ranks ih =>
    exact Nat.dvd_add (aligned h (List.mem_cons_self ..))
      (ih (fun a ha => aligned a (List.mem_cons_of_mem h ha)))

theorem mass_partition (H j : Nat) (ranks : List Nat) :
    mass H ranks = mass H (ranks.filter (fun h => h ≤ j)) +
      mass H (ranks.filter (fun h => j < h)) := by
  induction ranks with
  | nil => rfl
  | cons h ranks ih =>
    by_cases hj : h ≤ j
    · have hn : ¬ j < h := by omega
      simp only [List.filter_cons, decide_eq_true hj, decide_eq_false hn,
        Bool.false_eq_true, if_true, if_false, mass_cons]
      omega
    · have hp : j < h := by omega
      simp only [List.filter_cons, decide_eq_false hj, decide_eq_true hp,
        Bool.false_eq_true, if_true, if_false, mass_cons]
      omega

/-- The remaining gap bounds the number of ranks strictly above any cutoff.
The conclusion uses only the sorted order and the strict total-mass cap. -/
theorem tail_gap (ranks : List Nat) (H j : Nat)
    (ordered : ranks.Pairwise (fun a b => a ≤ b))
    (below : mass H ranks < 2 ^ H) :
    2 ^ (H - j) ≤ 2 ^ (tailCount ranks j) * (2 ^ H - mass H ranks) := by
  let coarse := ranks.filter (fun h => h ≤ j)
  let fine := ranks.filter (fun h => j < h)
  have partition : mass H ranks = mass H coarse + mass H fine :=
    mass_partition H j ranks
  have unitBudget : 2 ^ (H - j) ∣ 2 ^ H :=
    Nat.pow_dvd_pow 2 (by omega)
  have unitCoarse : 2 ^ (H - j) ∣ mass H coarse := by
    apply dvd_mass
    intro h hh
    have hj : h ≤ j := of_decide_eq_true (List.mem_filter.mp hh).2
    exact Nat.pow_dvd_pow 2 (by omega)
  have unitLower : 2 ^ (H - j) ≤ 2 ^ H - mass H coarse :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub unitBudget unitCoarse)
  have aligned : ∀ c ∈ fine.map (fun h => 2 ^ (H - h)),
      c ∣ 2 ^ H - mass H coarse := by
    intro c hc
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hc
    have hj : j < h := of_decide_eq_true (List.mem_filter.mp hh).2
    apply Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega))
    apply dvd_mass
    intro a ha
    have aj : a ≤ j := of_decide_eq_true (List.mem_filter.mp ha).2
    exact Nat.pow_dvd_pow 2 (by omega)
  have fineOrdered : (fine.map (fun h => 2 ^ (H - h))).Pairwise
      (fun a b => b ∣ a) :=
    (ordered.filter (fun h => j < h)).map (fun h => 2 ^ (H - h))
      (fun a b hab => Nat.pow_dvd_pow 2 (by omega))
  have fineBelow : (fine.map (fun h => 2 ^ (H - h))).sum <
      2 ^ H - mass H coarse := by
    change mass H fine < 2 ^ H - mass H coarse
    omega
  have gap := DyadicSubtreeCount.gap_bound
    (fine.map (fun h => 2 ^ (H - h))) (2 ^ H - mass H coarse)
    aligned fineOrdered fineBelow
  have residual : 2 ^ H - mass H coarse - mass H fine =
      2 ^ H - mass H ranks := by omega
  change 2 ^ H - mass H coarse ≤
    2 ^ (fine.map (fun h => 2 ^ (H - h))).length *
      (2 ^ H - mass H coarse - mass H fine) at gap
  rw [List.length_map, residual] at gap
  exact Nat.le_trans unitLower gap

/-- At mass at least `1 - 2^(-L)`, there are at least `L-j` ranks above `j`.
All masses are expressed using the common denominator `2^H`. -/
theorem tail_count_lower (ranks : List Nat) (H L j : Nat)
    (ordered : ranks.Pairwise (fun a b => a ≤ b))
    (below : mass H ranks < 2 ^ H)
    (hLH : L ≤ H) (hjL : j ≤ L)
    (near : 2 ^ H - 2 ^ (H - L) ≤ mass H ranks) :
    L - j ≤ tailCount ranks j := by
  have gap := tail_gap ranks H j ordered below
  have powBound : 2 ^ (H - L) ≤ 2 ^ H :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have gapBound : 2 ^ H - mass H ranks ≤ 2 ^ (H - L) := by omega
  have powerBound : 2 ^ (H - j) ≤ 2 ^ (tailCount ranks j + (H - L)) := by
    calc
      2 ^ (H - j) ≤ 2 ^ (tailCount ranks j) * (2 ^ H - mass H ranks) := gap
      _ ≤ 2 ^ (tailCount ranks j) * 2 ^ (H - L) :=
        Nat.mul_le_mul_left _ gapBound
      _ = _ := (Nat.pow_add 2 _ _).symm
  have exponentBound := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powerBound
  omega

/-- Strictly exceeding the threshold forces one extra rank above every cutoff. -/
theorem tail_count_strict (ranks : List Nat) (H L j : Nat)
    (ordered : ranks.Pairwise (fun a b => a ≤ b))
    (below : mass H ranks < 2 ^ H)
    (hLH : L ≤ H) (hjL : j ≤ L)
    (near : 2 ^ H - 2 ^ (H - L) < mass H ranks) :
    L - j < tailCount ranks j := by
  have gap := tail_gap ranks H j ordered below
  have powBound : 2 ^ (H - L) ≤ 2 ^ H :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have gapBound : 2 ^ H - mass H ranks < 2 ^ (H - L) := by omega
  have powerBound : 2 ^ (H - j) < 2 ^ (tailCount ranks j + (H - L)) := by
    calc
      2 ^ (H - j) ≤ 2 ^ (tailCount ranks j) * (2 ^ H - mass H ranks) := gap
      _ < 2 ^ (tailCount ranks j) * 2 ^ (H - L) :=
        Nat.mul_lt_mul_of_pos_left gapBound (Nat.pow_pos (by decide))
      _ = _ := (Nat.pow_add 2 _ _).symm
  have exponentBound := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp powerBound
  omega

end DyadicRankF2f3
