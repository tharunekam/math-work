import W19BoundedPivot

/-!
Limits of a fixed pivot-prefix statistic.

The three explicit positive nested profiles have identical pivot information
through any prescribed finite cut index, but the next boundary has any of
the three possible heights. This is a statement about the nested-list
encoding, not an ordinal Ramsey counterexample or a failure of finite-color
prediction. A full-terminal-history statistic can include the next height.
-/

namespace W19LookaheadLimits

open W19BoundedPivot

def lowProfile (k : ℕ) : List (List ℕ) := [[k + 1]]
def middleProfile (k : ℕ) : List (List ℕ) := [[k, 0]]
def highProfile (k : ℕ) : List (List ℕ) := [[k], [0]]

def zeroPivot (k : ℕ) : PivotCode k × PivotCode k :=
  ((⟨0, Nat.zero_lt_succ k⟩, ⟨0, Nat.zero_lt_succ k⟩),
   (⟨0, Nat.zero_lt_succ k⟩, ⟨0, Nat.zero_lt_succ k⟩))

theorem low_pivot (k i : ℕ) (hi : i ≤ k + 1) :
    nestedPivot i (lowProfile k) = zeroPivot i := by
  simp [nestedPivot, boundedPivot, outerCounts, mass, cutPivot,
    lowProfile, zeroPivot, hi, Nat.add_assoc]

theorem middle_pivot (k i : ℕ) (hi : i ≤ k) :
    nestedPivot i (middleProfile k) = zeroPivot i := by
  have hi' : i ≤ k + 1 := Nat.le_succ_of_le hi
  simp [nestedPivot, boundedPivot, outerCounts, mass, cutPivot,
    middleProfile, zeroPivot, hi, hi']

theorem high_pivot (k i : ℕ) (hi : i ≤ k) :
    nestedPivot i (highProfile k) = zeroPivot i := by
  simp [nestedPivot, boundedPivot, outerCounts, mass, cutPivot,
    highProfile, zeroPivot, hi]

/-- The entire bounded family of pivot observations is the same. -/
theorem all_prefix_pivots_agree (k i : ℕ) (hi : i ≤ k) :
    nestedPivot i (lowProfile k) = nestedPivot i (middleProfile k) ∧
      nestedPivot i (middleProfile k) = nestedPivot i (highProfile k) := by
  rw [low_pivot k i (Nat.le_succ_of_le hi), middle_pivot k i hi,
    high_pivot k i hi]
  exact ⟨rfl, rfl⟩

/-- Boundary height computed from the outer and inner ancestor indices of
two successive cuts. The three profiles below contain both cuts. -/
def nextHeight (k : ℕ) (blocks : List (List ℕ)) : ℕ :=
  let p := nestedPivot k blocks
  let q := nestedPivot (k + 1) blocks
  if p.1.1.val = q.1.1.val then
    if p.2.1.val = q.2.1.val then 1 else 2
  else 3

theorem low_next_height (k : ℕ) : nextHeight k (lowProfile k) = 1 := by
  simp [nextHeight, low_pivot, zeroPivot, Nat.le_succ]

theorem middle_next_height (k : ℕ) : nextHeight k (middleProfile k) = 2 := by
  have hk : ¬ k + 1 ≤ k := by omega
  simp [nextHeight, nestedPivot, boundedPivot, outerCounts, mass, cutPivot,
    middleProfile, Nat.add_assoc, hk]

theorem high_next_height (k : ℕ) : nextHeight k (highProfile k) = 3 := by
  have hk : ¬ k + 1 ≤ k := by omega
  simp [nextHeight, nestedPivot, boundedPivot, outerCounts, mass, cutPivot,
    highProfile, hk]

theorem profiles_have_next_cut (k : ℕ) :
    ((lowProfile k).map mass).sum = k + 2 ∧
      ((middleProfile k).map mass).sum = k + 2 ∧
      ((highProfile k).map mass).sum = k + 2 := by
  simp [lowProfile, middleProfile, highProfile, mass, Nat.add_assoc]

abbrev PrefixCode (k : ℕ) :=
  (i : Fin (k + 1)) → PivotCode i.val × PivotCode i.val

def prefixCode (k : ℕ) (blocks : List (List ℕ)) : PrefixCode k :=
  fun i => nestedPivot i.val blocks

theorem low_middle_prefix_code (k : ℕ) :
    prefixCode k (lowProfile k) = prefixCode k (middleProfile k) := by
  funext i
  exact (all_prefix_pivots_agree k i.val (Nat.le_of_lt_succ i.isLt)).1

/-- No deterministic function of these pivot-prefix observations computes
the next height on every valid nested profile. This does not restrict what
a finite-color refinement of full terminal histories can predict. -/
theorem no_next_height_from_prefix (k : ℕ) :
    ¬ ∃ f : PrefixCode k → ℕ,
      ∀ blocks : List (List ℕ),
        (∀ ds ∈ blocks, ds ≠ []) →
        k + 1 < (blocks.map mass).sum →
        f (prefixCode k blocks) = nextHeight k blocks := by
  rintro ⟨f, hf⟩
  have hL := hf (lowProfile k) (by simp [lowProfile])
    (by rw [(profiles_have_next_cut k).1]; omega)
  have hM := hf (middleProfile k) (by simp [middleProfile])
    (by rw [(profiles_have_next_cut k).2.1]; omega)
  rw [low_next_height] at hL
  rw [middle_next_height] at hM
  rw [low_middle_prefix_code] at hL
  omega

end W19LookaheadLimits
