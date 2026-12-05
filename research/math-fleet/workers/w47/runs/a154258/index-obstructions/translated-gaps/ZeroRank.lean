module
public import Init
public import Init.Omega

@[expose] public section
namespace A154258.Gaps

universe u

/-- The inductive hypothesis needed for an exponential sum: two consecutive
zeros give a zero of a shorter sequence, whose zeros propagate in both directions. -/
inductive ZeroRank {α : Type u} [Zero α] : Nat → (Nat → α) → Prop where
  | zero {f : Nat → α} (all : ∀ j, f j = 0) : ZeroRank 0 f
  | step {r : Nat} {f g : Nat → α} (short : ZeroRank r g)
      (two : ∀ j, f j = 0 → f (j+1) = 0 → g j = 0)
      (link : ∀ j, g j = 0 → (f j = 0 ↔ f (j+1) = 0)) :
      ZeroRank (r+1) f

theorem ZeroRank.identically_zero {α : Type u} [Zero α] {r : Nat} {f : Nat → α}
    (rank : ZeroRank r f) (start : Nat) (run : ∀ i < r, f (start+i) = 0) :
    ∀ j, f j = 0 := by
  induction rank with
  | zero all => exact all
  | @step r f g short two link ih =>
    have lower : ∀ i < r, g (start+i) = 0 := by
      intro i hi
      apply two (start+i) (run i (by omega))
      simpa only [Nat.add_assoc] using run (i+1) (by omega)
    have allg := ih lower
    have same (j : Nat) : f 0 = 0 ↔ f j = 0 := by
      induction j with
      | zero => exact Iff.rfl
      | succ j hj => exact hj.trans (link j (allg j))
    have atStart : f start = 0 := by simpa using run 0 (by omega)
    exact fun j => (same j).mp ((same start).mpr atStart)

theorem ZeroRank.escape_in_every_interval {α : Type u} [Zero α] {r : Nat} {f : Nat → α}
    (rank : ZeroRank r f) (w : ∃ j, f j ≠ 0) (start : Nat) :
    ∃ i < r, f (start+i) ≠ 0 := by
  classical
  apply Classical.byContradiction
  intro missing
  have all : ∀ i < r, f (start+i) = 0 := by
    intro i hi
    apply Classical.byContradiction
    intro h
    exact missing ⟨i,hi,h⟩
  obtain ⟨j,hj⟩ := w
  exact hj (rank.identically_zero start all j)

/-- Uniform one-dimensional bounds produce escape in any two independently
translated intervals. -/
theorem escape_in_rectangle (P : Nat → Nat → Prop) (width height : Nat)
    (rows : ∀ s t, P s t → ∀ a, ∃ i < width, P (a+i) t)
    (columns : ∀ s t, P s t → ∀ b, ∃ j < height, P s (b+j))
    (w : ∃ s t, P s t) (a b : Nat) :
    ∃ i < width, ∃ j < height, P (a+i) (b+j) := by
  obtain ⟨s,t,h⟩ := w
  obtain ⟨i,hi,ht⟩ := rows s t h a
  obtain ⟨j,hj,hs⟩ := columns (a+i) t ht b
  exact ⟨i,hi,j,hj,hs⟩

end A154258.Gaps
#print axioms A154258.Gaps.ZeroRank.escape_in_every_interval
#print axioms A154258.Gaps.escape_in_rectangle
