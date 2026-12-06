import GroupedMask
import Orientation
import ForwardCap45

namespace Erdos142Interval90.DenseHalves
open FourTermInterval FourTermInterval.Extrema FourTermInterval.Capped FourTermInterval.GroupedMask

private theorem prefix_of_count (s : Nat → Bool) (n k : Nat) (enough : k ≤ count s 0 n) :
    ∃ c ≤ n, count s 0 c = k := by
  induction n with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero enough
    exact ⟨0, Nat.le_refl _, hk.symm⟩
  | succ n ih =>
    by_cases small : k ≤ count s 0 n
    · obtain ⟨c, within, matched⟩ := ih small
      exact ⟨c, by omega, matched⟩
    · have step := count_append s 0 n 1
      change count s 0 (n+1) = count s 0 n + ((if s (0+n) then 1 else 0) + 0) at step
      refine ⟨n+1, Nat.le_refl _, ?_⟩
      split at step <;> omega

private theorem count_empty (i n : Nat) : count (fun _ => false) i n = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [count, ih]

/-- Thin the first half to any specified size while preserving every selected point in the other half. -/
theorem thin_left {s : Nat → Bool} {k : Nat} (free : Free s 90) (enough : k ≤ count s 0 45) :
    ∃ t : Nat → Bool, Free t 90 ∧ count t 0 45 = k ∧ count t 45 45 = count s 45 45 := by
  obtain ⟨cut, within, chosen⟩ := prefix_of_count s 45 k enough
  let t := fun i => if i < cut ∨ 45 ≤ i then s i else false
  have retained {i : Nat} (on : t i = true) : s i = true := by
    by_cases keep : i < cut ∨ 45 ≤ i
    · simpa only [t, if_pos keep] using on
    · simp only [t, if_neg keep, Bool.false_eq_true] at on
  have legal : Free t 90 := by
    intro a d positive room h0 h1 h2 h3
    exact free a d positive room (retained h0) (retained h1) (retained h2) (retained h3)
  have first : count t 0 cut = count s 0 cut := by
    apply count_agree
    intro i _ inside
    have keep : i < cut ∨ 45 ≤ i := Or.inl (by omega)
    simp only [t, if_pos keep]
  have gap : count t cut (45-cut) = count (fun _ => false) cut (45-cut) := by
    apply count_agree
    intro i afterCut beforeEnd
    have drop : ¬(i < cut ∨ 45 ≤ i) := by omega
    simp only [t, if_neg drop]
  have splitLeft := count_append t 0 cut (45-cut)
  rw [show cut+(45-cut) = 45 by omega, Nat.zero_add, first, gap, count_empty, Nat.add_zero] at splitLeft
  refine ⟨t, legal, splitLeft.trans chosen, ?_⟩
  apply count_agree
  intro i afterMiddle _
  have keep : i < cut ∨ 45 ≤ i := Or.inr afterMiddle
  simp only [t, if_pos keep]

/-- Once every 22-point left half forces at most 18 opposite points, the exact
width-45 capacity 24 bounds the complete 90-site interval by 42. -/
theorem upper42_of_thinning
    (exact22 : ∀ t : Nat → Bool, Free t 90 → count t 0 45 = 22 → count t 0 90 ≤ 40)
    {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 42 := by
  have directional (u : Nat → Bool) (legal : Free u 90) (large : 22 ≤ count u 0 45) :
      count u 0 90 ≤ 42 := by
    obtain ⟨t, ft, left, right⟩ := thin_left legal large
    have limited := exact22 t ft left
    have tTotal : count t 0 90 = count t 0 45 + count t 45 45 := count_append t 0 45 45
    have uTotal : count u 0 90 = count u 0 45 + count u 45 45 := count_append u 0 45 45
    have leftCap : count u 0 45 ≤ 24 := bound_sound ForwardCap45.all legal 0 45 (by decide)
    omega
  by_cases hasLeft : 22 ≤ count s 0 45
  · exact directional s free hasLeft
  · by_cases hasRight : 22 ≤ count s 45 45
    · have exchanged : count (Orientation.reflect 90 s) 0 45 = count s 45 45 :=
        Orientation.count_reflect s 90 0 45 (by decide)
      have same : count (Orientation.reflect 90 s) 0 90 = count s 0 90 :=
        Orientation.count_reflect s 90 0 90 (by decide)
      have result := directional _ (Orientation.free_reflect free) (by omega : 22 ≤ count (Orientation.reflect 90 s) 0 45)
      omega
    · have sum : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
      omega

end Erdos142Interval90.DenseHalves
