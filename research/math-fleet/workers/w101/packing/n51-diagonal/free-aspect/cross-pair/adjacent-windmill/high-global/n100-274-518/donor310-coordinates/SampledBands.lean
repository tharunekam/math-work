import Mathlib.Tactic

namespace W101.SampledBands

structure Box where
  x : ℕ
  y : ℕ
  width : ℕ
  height : ℕ

def Box.hasX (b : Box) (p : ℕ) : Prop := b.x ≤ p ∧ p < b.x + b.width
def Box.hasY (b : Box) (p : ℕ) : Prop := b.y ≤ p ∧ p < b.y + b.height

def Box.separated (b c : Box) : Prop :=
  b.x + b.width ≤ c.x ∨ c.x + c.width ≤ b.x ∨
  b.y + b.height ≤ c.y ∨ c.y + c.height ≤ b.y

inductive Axis
  | horizontal | vertical
  deriving DecidableEq

/-- A sampled row or column meeting the distinguished rectangle and a
given outside tile. Both incidences are on integral half-open intervals. -/
def hits (tile frame : Box) (step : ℕ) : Axis → ℕ → Prop
  | .horizontal, i =>
      frame.hasY (frame.y + i*step) ∧ tile.hasY (frame.y + i*step)
  | .vertical, i =>
      frame.hasX (frame.x + i*step) ∧ tile.hasX (frame.x + i*step)

private theorem singleIndex {a length base step i j : ℕ}
    (short : length ≤ step)
    (hi : a ≤ base + i*step ∧ base + i*step < a + length)
    (hj : a ≤ base + j*step ∧ base + j*step < a + length) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have h := Nat.mul_le_mul_right step (Nat.succ_le_of_lt hij)
    rw [Nat.succ_mul] at h
    omega
  · have h := Nat.mul_le_mul_right step (Nat.succ_le_of_lt hji)
    rw [Nat.succ_mul] at h
    omega

private theorem crossImpossible {b c : Box} {x y : ℕ} (sep : b.separated c)
    (bx : b.hasX x) (cx : c.hasX x) (by' : b.hasY y) (cy : c.hasY y) : False := by
  unfold Box.separated at sep
  unfold Box.hasX at bx cx
  unfold Box.hasY at by' cy
  omega

/-- Each actual outside tile supplies at most one sampled line in total,
including both horizontal and vertical lines. -/
theorem incidence_unique {tile frame : Box} {step i j : ℕ} {a b : Axis}
    (sep : tile.separated frame) (sw : tile.width ≤ step) (sh : tile.height ≤ step)
    (h₁ : hits tile frame step a i) (h₂ : hits tile frame step b j) :
    a = b ∧ i = j := by
  cases a <;> cases b
  · exact ⟨rfl, singleIndex sh h₁.2 h₂.2⟩
  · exact (crossImpossible sep h₂.2 h₂.1 h₁.2 h₁.1).elim
  · exact (crossImpossible sep h₁.2 h₁.1 h₂.2 h₂.1).elim
  · exact ⟨rfl, singleIndex sw h₁.2 h₂.2⟩

#print axioms incidence_unique

end W101.SampledBands
