import IntervalSearch

namespace Erdos142Interval90.ParityJoin

open FourTermInterval

/-- Two fixed-side and two moving-side indices of one mixed progression. -/
structure Row where
  f₀ : Nat
  f₁ : Nat
  g₀ : Nat
  g₁ : Nat
  first : Nat
  step : Nat
  fixedFirst : Bool

def legal (width p : Nat) (r : Row) : Bool :=
  decide (0 < r.step ∧ r.first + 3*r.step < width) &&
  if r.fixedFirst then
    decide (2*r.f₀+p = r.first ∧ 2*r.g₀+(1-p) = r.first+r.step ∧
      2*r.f₁+p = r.first+2*r.step ∧ 2*r.g₁+(1-p) = r.first+3*r.step)
  else
    decide (2*r.g₀+(1-p) = r.first ∧ 2*r.f₀+p = r.first+r.step ∧
      2*r.g₁+(1-p) = r.first+2*r.step ∧ 2*r.f₁+p = r.first+3*r.step)

theorem cannot_cover {width p : Nat} {r : Row} (ok : legal width p r = true)
    {s : Nat → Bool} (free : Free s width) (f₀ : s (2*r.f₀+p) = true)
    (f₁ : s (2*r.f₁+p) = true) (g₀ : s (2*r.g₀+(1-p)) = true)
    (g₁ : s (2*r.g₁+(1-p)) = true) : False := by
  have h := Bool.and_eq_true.mp ok
  obtain ⟨pos, inside⟩ := of_decide_eq_true h.1
  cases side : r.fixedFirst
  · have order := h.2
    simp [side] at order
    rcases order with ⟨a, b, c, d⟩
    exact free r.first r.step pos inside (a ▸ g₀) (b ▸ f₀) (c ▸ g₁) (d ▸ f₁)
  · have order := h.2
    simp [side] at order
    rcases order with ⟨a, b, c, d⟩
    exact free r.first r.step pos inside (a ▸ f₀) (b ▸ g₀) (c ▸ f₁) (d ▸ g₁)

/-- Bit i of column j records whether moving candidate i contains point j. -/
def blocked (fixed : Nat) (columns : Nat → Nat) : List Row → Nat
  | [] => 0
  | r :: rows =>
    (if fixed.testBit r.f₀ && fixed.testBit r.f₁ then columns r.g₀ &&& columns r.g₁ else 0)
      ||| blocked fixed columns rows

def survivors (universe fixed : Nat) (columns : Nat → Nat) (rows : List Row) :=
  universe ^^^ (universe &&& blocked fixed columns rows)

/-- A progression-free selector survives every row of the bit-parallel join.
The representation permits either original parity on the fixed side. -/
theorem keeps_free {s : Nat → Bool} {width p fixed entry universe : Nat}
    (free : Free s width) (inUniverse : universe.testBit entry = true)
    (columns : Nat → Nat) (rows : List Row)
    (rowsOK : ∀ r ∈ rows, legal width p r = true)
    (left : ∀ j, fixed.testBit j = true → s (2*j+p) = true)
    (right : ∀ j, (columns j).testBit entry = true → s (2*j+(1-p)) = true) :
    (survivors universe fixed columns rows).testBit entry = true := by
  have clear : (blocked fixed columns rows).testBit entry = false := by
    induction rows with
    | nil => simp [blocked]
    | cons r rs ih =>
      have tail := ih (fun x hx => rowsOK x (List.mem_cons_of_mem r hx))
      simp only [blocked, Nat.testBit_or, tail, Bool.or_false]
      by_cases active : (fixed.testBit r.f₀ && fixed.testBit r.f₁) = true
      · simp only [active, if_true, Nat.testBit_and]
        apply Bool.eq_false_iff.mpr
        intro conflict
        have hs := Bool.and_eq_true.mp active
        have ht := Bool.and_eq_true.mp conflict
        exact cannot_cover (rowsOK r (by simp)) free
          (left _ hs.1) (left _ hs.2) (right _ ht.1) (right _ ht.2)
      · simp [active]
  simp [survivors, Nat.testBit_and, Nat.testBit_xor, clear, inUniverse]

/-- If the computed result is a submask of the recorded entries, every
realizable selection has its catalogue bit set in the record. -/
theorem covered {valid listed i : Nat} (inValid : valid.testBit i = true)
    (subset : valid &&& listed = valid) : listed.testBit i = true := by
  have bit := congrArg (fun n : Nat => n.testBit i) subset
  simpa only [Nat.testBit_and, inValid, Bool.true_and] using bit

#print axioms cannot_cover
#print axioms keeps_free
#print axioms covered

end Erdos142Interval90.ParityJoin
