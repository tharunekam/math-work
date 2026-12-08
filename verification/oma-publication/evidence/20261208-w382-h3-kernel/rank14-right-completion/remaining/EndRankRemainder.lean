import RankFourteenRight

namespace OMA.Erdos142P23Suffix.FourTermInterval

/-- The two end blocks of width 23 in the first 45 sites share exactly site 22. -/
theorem end_block_sum (s : Nat → Bool) :
    count s 0 23 + count s 22 23 = count s 0 45 + count s 22 1 := by
  have first := count_append s 0 22 1
  have all := count_append s 0 22 23
  change count s 0 23 = count s 0 22 + count s 22 1 at first
  change count s 0 45 = count s 0 22 + count s 22 23 at all
  omega

def endRank (s : Nat → Bool) : Nat := max (count s 0 23) (count s 22 23)

theorem endRank_bounds {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23) :
    12 ≤ endRank s ∧ endRank s ≤ 14 := by
  have upperA := Capped.bound_sound ForwardCap44.all free 0 23 (by decide)
  have upperB := Capped.bound_sound ForwardCap44.all free 22 23 (by decide)
  change count s 0 23 ≤ 14 at upperA
  change count s 22 23 ≤ 14 at upperB
  have sum := end_block_sum s
  have coverA := Nat.le_max_left (count s 0 23) (count s 22 23)
  have coverB := Nat.le_max_right (count s 0 23) (count s 22 23)
  unfold endRank
  exact ⟨by omega, Nat.max_le.mpr ⟨upperA,upperB⟩⟩

/-- The previously checked 62-board proof closes the entire maximal-rank-14 class. -/
theorem opposite23_at_max_fourteen {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 23) (rank : endRank s = 14) : count s 45 45 ≤ 17 := by
  apply opposite23_at_either_fourteen free left
  unfold endRank at rank
  rcases Nat.le_total (count s 0 23) (count s 22 23) with ab | ba
  · exact Or.inl ((Nat.max_eq_right ab).symm.trans rank)
  · have mirror := halfMirror_count s 22 23 (by decide)
    change count (halfMirror s) 22 23 = count s 0 23 at mirror
    exact Or.inr (mirror.trans ((Nat.max_eq_left ba).symm.trans rank))

def EndRankStatement (k : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → count s 0 45 = 23 → endRank s = k → count s 45 45 ≤ 17

theorem opposite23_iff_two_remaining :
    (∀ s : Nat → Bool, Free s 90 → count s 0 45 = 23 → count s 45 45 ≤ 17) ↔
        EndRankStatement 12 ∧ EndRankStatement 13 := by
  constructor
  · intro complete
    exact ⟨fun s f h _ => complete s f h, fun s f h _ => complete s f h⟩
  · rintro ⟨twelve,thirteen⟩ s free left
    obtain ⟨lo,hi⟩ := endRank_bounds free left
    by_cases r12 : endRank s = 12
    · exact twelve s free left r12
    by_cases r13 : endRank s = 13
    · exact thirteen s free left r13
    exact opposite23_at_max_fourteen free left (by omega)

#print axioms end_block_sum
#print axioms endRank_bounds
#print axioms opposite23_at_max_fourteen
#print axioms opposite23_iff_two_remaining
end OMA.Erdos142P23Suffix.FourTermInterval
