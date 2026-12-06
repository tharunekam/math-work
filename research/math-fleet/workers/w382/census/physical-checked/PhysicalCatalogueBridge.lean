import PhysicalDecisionJoin

namespace Erdos142Interval90.PhysicalDecision.Checked
open FourTermInterval FourTermInterval.Extrema

/-- Restricting selected sites to a certified subset on the left preserves the entire right half. -/
theorem safe_contained {w b : Nat} (safe : Safe w b) (small : w < 2^45)
    {s : Nat → Bool} (free : Free s 90) (contained : ∀ i < 45, w.testBit i = true → s i = true) :
    count s 45 45 ≤ b := by
  let sub := fun i => if i < 45 then w.testBit i else s i
  have subset (i : Nat) (h : sub i = true) : s i = true := by
    by_cases within : i < 45
    · exact contained i within (by simpa only [sub,if_pos within] using h)
    · simpa only [sub,if_neg within] using h
  have good : Free sub 90 := by
    intro a d pos within v x y z
    exact free a d pos within (subset _ v) (subset _ x) (subset _ y) (subset _ z)
  have fixed : mask sub 0 45 = w := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases early : i < 45
    · rw [mask_testBit _ _ _ _ early, Nat.zero_add]
      simp only [sub,if_pos early]
    · have power := Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
        (Erdos142Interval90.TruthColumns.mask_bounded sub 0 45) power),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small power)]
  have agrees (start len : Nat) (late : 45 ≤ start) : count sub start len = count s start len := by
    induction len generalizing start with
    | zero => rfl
    | succ len ih =>
      simp only [count,sub,if_neg (show ¬ start < 45 by omega)]
      exact congrArg (fun z => (if s start then 1 else 0) + z) (ih (start+1) (by omega))
  rw [←agrees 45 45 (by decide)]
  exact safe good fixed

def CatalogueCovered (words : List Nat) := ∀ (s : Nat → Bool), Free s 45 → 23 ≤ count s 0 45 →
  ∃ w ∈ words, ∀ i < 45, w.testBit i = true → s i = true

theorem dense_right {words : List Nat} {rows : List (Nat × Nat)} (cover : CatalogueCovered words)
    (checked : Accurate rows) (index : ∀ w ∈ words, (w,17) ∈ rows ∧ w < 2^45)
    {s : Nat → Bool} (free : Free s 90) (dense : 23 ≤ count s 0 45) : count s 45 45 ≤ 17 := by
  have half : Free s 45 := by
    intro a d pos room
    exact free a d pos (by omega)
  obtain ⟨w,member,sub⟩ := cover s half dense
  obtain ⟨row,small⟩ := index w member
  exact safe_contained (checked (w,17) row) small free sub

#print axioms dense_right
end Erdos142Interval90.PhysicalDecision.Checked
