import Lean

universe u

namespace W382Interval

/-- Join the four dense-half implications. The counted objects may use any representation. -/
theorem joinUpper {α : Type u} (good : α → Prop) (left total : α → Nat) (reverse : α → α)
    (reverse_good : ∀ s, good s → good (reverse s))
    (reverse_total : ∀ s, good s → total (reverse s) = total s)
    (split : ∀ s, good s → total s = left s + left (reverse s))
    (cap : ∀ s, good s → left s ≤ 24)
    (c21 : ∀ s, good s → left s = 21 → total s ≤ 40)
    (c22 : ∀ s, good s → left s = 22 → total s ≤ 40)
    (c23 : ∀ s, good s → left s = 23 → total s ≤ 40)
    (c24 : ∀ s, good s → left s = 24 → total s ≤ 40) :
    ∀ s, good s → total s ≤ 40 := by
  have high (s : α) (hs : good s) (large : 21 ≤ left s) : total s ≤ 40 := by
    have bounded := cap s hs
    have cases' : left s = 21 ∨ left s = 22 ∨ left s = 23 ∨ left s = 24 := by omega
    rcases cases' with e | e | e | e
    · exact c21 s hs e
    · exact c22 s hs e
    · exact c23 s hs e
    · exact c24 s hs e
  intro s hs
  by_cases hleft : 21 ≤ left s
  · exact high s hs hleft
  by_cases hright : 21 ≤ left (reverse s)
  · calc
      total s = total (reverse s) := (reverse_total s hs).symm
      _ ≤ 40 := high (reverse s) (reverse_good s hs) hright
  have hsum := split s hs
  omega

def mark (s : Nat → Bool) (i : Nat) : Nat := if s i then 1 else 0

def countOn (s : Nat → Bool) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countOn s a n + mark s (a + n)

def flip (w : Nat) (s : Nat → Bool) (i : Nat) : Bool := s (w - 1 - i)

def Free (s : Nat → Bool) (w : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a + 3 * d < w →
    ¬ (s a = true ∧ s (a + d) = true ∧ s (a + 2 * d) = true ∧ s (a + 3 * d) = true)

theorem joinCount (s : Nat → Bool) (a k n : Nat) :
    countOn s a (k + n) = countOn s a k + countOn s (a + k) n := by
  induction n with
  | zero => simp [countOn]
  | succ n ih =>
    simpa only [Nat.add_succ, countOn, Nat.add_assoc] using
      congrArg (fun z : Nat => z + mark s (a + (k + n))) ih

theorem headCount (s : Nat → Bool) (a n : Nat) :
    countOn s a (n + 1) = mark s a + countOn s (a + 1) n := by
  simpa only [Nat.one_add, countOn, Nat.add_zero, Nat.zero_add] using joinCount s a 1 n

theorem flipCount (s : Nat → Bool) (w a n : Nat) (hw : a + n ≤ w) :
    countOn (flip w s) a n = countOn s (w - (a + n)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev : a + n ≤ w := by omega
    have nextBase : w - (a + n) = w - (a + (n + 1)) + 1 := by omega
    have lastIndex : w - 1 - (a + n) = w - (a + (n + 1)) := by omega
    change countOn (flip w s) a n + mark (flip w s) (a + n) =
      countOn s (w - (a + (n + 1))) (n + 1)
    rw [ih prev, headCount, nextBase]
    have lastMark : mark (flip w s) (a + n) = mark s (w - (a + (n + 1))) := by
      unfold mark flip
      rw [lastIndex]
    rw [lastMark]
    exact Nat.add_comm _ _

theorem flipFree {s : Nat → Bool} {w : Nat} (h : Free s w) : Free (flip w s) w := by
  intro a d hd ha hit
  rcases hit with ⟨h₀, h₁, h₂, h₃⟩
  let b := w - 1 - (a + 3 * d)
  have end' : b + 3 * d < w := by dsimp [b]; omega
  apply h b d hd end'
  change s (w - 1 - a) = true at h₀
  change s (w - 1 - (a + d)) = true at h₁
  change s (w - 1 - (a + 2 * d)) = true at h₂
  change s (w - 1 - (a + 3 * d)) = true at h₃
  have e₁ : b + d = w - 1 - (a + 2 * d) := by dsimp [b]; omega
  have e₂ : b + 2 * d = w - 1 - (a + d) := by dsimp [b]; omega
  have e₃ : b + 3 * d = w - 1 - a := by dsimp [b]; omega
  exact ⟨h₃, e₁.symm ▸ h₂, e₂.symm ▸ h₁, e₃.symm ▸ h₀⟩

/-- The full 90-site conclusion from kernel proofs of the five named caps. -/
theorem ninety
    (cap45 : ∀ s, Free s 45 → countOn s 0 45 ≤ 24)
    (c21 : ∀ s, Free s 90 → countOn s 0 45 = 21 → countOn s 0 90 ≤ 40)
    (c22 : ∀ s, Free s 90 → countOn s 0 45 = 22 → countOn s 0 90 ≤ 40)
    (c23 : ∀ s, Free s 90 → countOn s 0 45 = 23 → countOn s 0 90 ≤ 40)
    (c24 : ∀ s, Free s 90 → countOn s 0 45 = 24 → countOn s 0 90 ≤ 40) :
    ∀ s, Free s 90 → countOn s 0 90 ≤ 40 := by
  apply joinUpper (fun s => Free s 90) (fun s => countOn s 0 45)
    (fun s => countOn s 0 90) (flip 90)
  · exact fun _ h => flipFree h
  · intro s _
    simpa using flipCount s 90 0 90 (by decide)
  · intro s _
    have reversed : countOn (flip 90 s) 0 45 = countOn s 45 45 := by
      simpa using flipCount s 90 0 45 (by decide)
    rw [reversed]
    exact joinCount s 0 45 45
  · intro s h
    apply cap45 s
    intro a d hd ha
    exact h a d hd (by omega)
  · exact c21
  · exact c22
  · exact c23
  · exact c24

/-- Finite evaluation of every physical progression, with both endpoints included. -/
def checks (s : Nat → Bool) (w : Nat) : Bool :=
  (List.range (w / 3 + 1)).all fun d =>
    (List.range (w - 3 * d)).all fun a =>
      d == 0 || !(s a && s (a + d) && s (a + 2 * d) && s (a + 3 * d))

theorem freeOfChecks {s : Nat → Bool} {w : Nat} (hc : checks s w = true) : Free s w := by
  intro a d hd ha hit
  have stepMem : d ∈ List.range (w / 3 + 1) := List.mem_range.mpr (by omega)
  have startMem : a ∈ List.range (w - 3 * d) := List.mem_range.mpr (by omega)
  unfold checks at hc
  have atStep := List.all_eq_true.mp hc d stepMem
  have atStart := List.all_eq_true.mp atStep a startMem
  rcases hit with ⟨h₀,h₁,h₂,h₃⟩
  simp [Nat.ne_of_gt hd, h₀, h₁, h₂, h₃] at atStart

/-- The earliest named 87-site 40-point core, embedded into the 90-site interval. -/
def oldCore : Nat → Bool := Nat.testBit 129748919153371776719903287

theorem oldCoreForty : Free oldCore 90 ∧ countOn oldCore 0 90 = 40 := by
  constructor
  · apply freeOfChecks
    decide
  · decide

end W382Interval
