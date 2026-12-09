prelude
import Init.Omega

namespace Rule30SectionEdge

abbrev Profile := (Nat → Bool) × (Nat → Bool)

def Signal (p : Profile) (x d : Nat) : Prop :=
  (p.2 x || p.1 x) = true ∧
  (∀ j, x < j → j ≤ x + d → p.1 j = false) ∧
  (∀ j, x < j → j < x + d → p.2 j = false)

def iterate (F : Profile → Profile) : Nat → Profile → Profile
  | 0, p => p
  | d + 1, p => iterate F d (F p)

section

variable (F : Profile → Profile)
variable (oddTick : ∀ (p : Profile) (i : Nat),
  (F p).1 (i+1) = (p.1 (i+1) ^^ (p.2 i || p.1 i)))
variable (evenTick : ∀ (p : Profile) (i : Nat),
  (F p).2 (i+1) = (p.2 (i+1) ^^ ((F p).1 (i+1) || p.2 i)))

include oddTick in
theorem first (p : Profile) (x d : Nat) (h : Signal p x (d+1)) :
    (F p).1 (x+1) = true := by
  rw [oddTick, h.2.1 (x+1) (by omega) (by omega), h.1]
  rfl

include oddTick evenTick

theorem advance (p : Profile) (x d : Nat) (h : Signal p x (d+1)) :
    Signal (F p) (x+1) d := by
  have black := first F oddTick p x d h
  have zeroA : ∀ j, x+1 < j → j ≤ (x+1)+d → (F p).1 j = false := by
    intro j hl hu
    cases j with
    | zero => omega
    | succ k =>
      rw [oddTick, h.2.1 (k+1) (by omega) (by omega),
        h.2.2 k (by omega) (by omega), h.2.1 k (by omega) (by omega)]
      rfl
  refine ⟨?_, zeroA, ?_⟩
  · rw [black]
    cases (F p).2 (x+1) <;> rfl
  · intro j hl hu
    cases j with
    | zero => omega
    | succ k =>
      rw [evenTick, h.2.2 (k+1) (by omega) (by omega),
        zeroA (k+1) (by omega) (by omega), h.2.2 k (by omega) (by omega)]
      rfl

theorem reaches (p : Profile) (x d : Nat) (h : Signal p x (d+1)) :
    (iterate F (d+1) p).1 (x+d+1) = true := by
  induction d generalizing x p with
  | zero => exact first F oddTick p x 0 h
  | succ d ih =>
    have h' := advance F oddTick evenTick p x (d+1) h
    have eqIdx : x+(d+1)+1 = (x+1)+d+1 := by omega
    rw [eqIdx]
    exact ih (p := F p) (x := x+1) h'

/-- An all-white A profile B-word beginning in one then continuing with d zeros
forces a black A bit d+1 ticks later, independent of all exterior B bits. -/
theorem forbidden (p : Profile) (x d : Nat)
    (white : ∀ j, p.1 j = false) (head : p.2 x = true)
    (zeros : ∀ j, x < j → j < x+(d+1) → p.2 j = false) :
    (iterate F (d+1) p).1 (x+d+1) = true := by
  apply reaches F oddTick evenTick
  refine ⟨?_, fun j _ _ => white j, zeros⟩
  rw [head]
  rfl

end
end Rule30SectionEdge

#print axioms Rule30SectionEdge.first
#print axioms Rule30SectionEdge.advance
#print axioms Rule30SectionEdge.reaches
#print axioms Rule30SectionEdge.forbidden
