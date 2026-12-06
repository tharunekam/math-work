import WeightedFoldedWalk

/-! Signed sums are preserved by contracting consecutive blocks to signed sums
of their entries. The obstruction at zero is invariant under cyclic cuts. -/

noncomputable section

namespace MathFleet.W58.SignedBlocks

open MathFleet.W58.WeightedFoldedWalk

private def signed (flipped : Bool) (w : ℝ) : ℝ := if flipped then -w else w

private theorem prepend {ws : List ℝ} {s : ℝ} (hs : SignedSum ws s) (w : ℝ) (b : Bool) :
    SignedSum (w :: ws) (s + signed b w) := by
  cases b
  · exact SignedSum.plus w hs
  · simpa [signed, sub_eq_add_neg] using SignedSum.minus w hs

private theorem split_cons {w s : ℝ} {ws : List ℝ} (h : SignedSum (w :: ws) s) :
    ∃ c b, SignedSum ws c ∧ s = c + signed b w := by
  cases h with
  | plus => exact ⟨_, false, by assumption, rfl⟩
  | minus => exact ⟨_, true, by assumption, sub_eq_add_neg ..⟩

theorem negate {ws : List ℝ} {s : ℝ} (hs : SignedSum ws s) : SignedSum ws (-s) := by
  induction hs with
  | nil => simpa using SignedSum.nil
  | plus w _ ih =>
    convert SignedSum.minus w ih using 1
    ring
  | minus w _ ih =>
    convert SignedSum.plus w ih using 1
    ring

theorem append {xs ys : List ℝ} {a b : ℝ}
    (ha : SignedSum xs a) (hb : SignedSum ys b) : SignedSum (xs ++ ys) (a + b) := by
  induction ha with
  | nil => simpa using hb
  | plus w _ ih =>
    rw [add_right_comm _ w b]
    exact SignedSum.plus w ih
  | minus w _ ih =>
    rw [sub_eq_add_neg, add_right_comm _ (-w) b, ← sub_eq_add_neg]
    exact SignedSum.minus w ih

theorem split_append (xs ys : List ℝ) {s : ℝ} (hs : SignedSum (xs ++ ys) s) :
    ∃ a b, SignedSum xs a ∧ SignedSum ys b ∧ s = a + b := by
  induction xs generalizing s with
  | nil =>
    exact ⟨0, s, SignedSum.nil, hs, (zero_add s).symm⟩
  | cons w xs ih =>
    obtain ⟨c, flip, hc, he⟩ := split_cons hs
    obtain ⟨a, b, ha, hb, hab⟩ := ih hc
    exact ⟨a + signed flip w, b, prepend ha w flip, hb, by linarith only [he, hab]⟩

theorem cyclic_cut (xs ys : List ℝ) {s : ℝ} :
    SignedSum (xs ++ ys) s ↔ SignedSum (ys ++ xs) s := by
  constructor
  · intro h
    obtain ⟨a, b, ha, hb, rfl⟩ := split_append xs ys h
    simpa [add_comm] using append hb ha
  · intro h
    obtain ⟨a, b, ha, hb, rfl⟩ := split_append ys xs h
    simpa [add_comm] using append hb ha

structure Block where
  weights : List ℝ
  value : ℝ
  realization : SignedSum weights value

def original : List Block → List ℝ
  | [] => []
  | b :: bs => b.weights ++ original bs

theorem expand (bs : List Block) {s : ℝ} (h : SignedSum (bs.map Block.value) s) :
    SignedSum (original bs) s := by
  induction bs generalizing s with
  | nil => exact h
  | cons b bs ih =>
    obtain ⟨c, flip, hc, he⟩ := split_cons h
    have tail := ih hc
    have front : SignedSum b.weights (signed flip b.value) := by
      cases flip
      · exact b.realization
      · exact negate b.realization
    rw [he, add_comm c]
    exact append front tail

theorem generic_after_contraction (bs : List Block)
    (h : ¬ SignedSum (original bs) 0) : ¬ SignedSum (bs.map Block.value) 0 :=
  fun hs => h (expand bs hs)

#print axioms cyclic_cut
#print axioms expand
#print axioms generic_after_contraction

end MathFleet.W58.SignedBlocks
