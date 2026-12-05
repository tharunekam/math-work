import WordBound

namespace A087597.DigitLanguage

def seen (s : Nat) (x : Fin 10) : Bool :=
  s.testBit (min x.val (9-x.val))

def stepSize (x y : Fin 10) : Nat :=
  max x.val y.val - min x.val y.val

def finish (s : Nat) : List Nat → Nat
  | [] => s
  | d :: ds => finish (transition s d) ds

def walkWord (x : Fin 10) : List (Fin 10) → List Nat
  | [] => []
  | y :: ys => stepSize x y :: walkWord y ys

private theorem step_forward (s : Fin 32) (x y : Fin 10) (hx : seen s x = true) :
    seen (transition s (stepSize x y)) y = true := by
  exact (by decide : ∀ (s : Fin 32) (x y : Fin 10), seen s x = true →
    seen (transition s (stepSize x y)) y = true) s x y hx

private theorem seen_ne_zero (s : Nat) (x : Fin 10) (h : seen s x = true) : s ≠ 0 := by
  rintro rfl
  have hn : ∀ x : Fin 10, seen 0 x = false := by decide
  rw [hn] at h
  contradiction

theorem accepts_physical_walk (s : Nat) (x : Fin 10) (ys : List (Fin 10))
    (hs : s < 32) (hx : seen s x = true) : finish s (walkWord x ys) ≠ 0 := by
  induction ys generalizing s x with
  | nil => exact seen_ne_zero s x hx
  | cons y ys ih =>
    have h := step_forward ⟨s,hs⟩ x y hx
    exact ih _ y (Nat.lt_succ_of_le Nat.and_le_right) h

theorem accepts_from_full (x : Fin 10) (ys : List (Fin 10)) :
    finish 31 (walkWord x ys) ≠ 0 := by
  exact accepts_physical_walk 31 x ys (by decide)
    ((by decide : ∀ x : Fin 10, seen 31 x = true) x)

#print axioms A087597.DigitLanguage.accepts_from_full
end A087597.DigitLanguage
