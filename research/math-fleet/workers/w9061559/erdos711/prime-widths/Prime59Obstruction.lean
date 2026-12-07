import Init

/-! A 110-slot translate admitting no matching for the primes through 59. -/

namespace PrimeWidth59Obstruction

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def first : Nat := 4263986561

private def six {α : Type} (a b c d e f : α) (i : Fin 6) : α :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

def row : Fin 6 → Nat := six 37 41 43 47 53 59
def low : Fin 6 → Nat := six 36 32 36 32 20 20
def high : Fin 6 → Nat := six 73 73 79 79 73 79
private def firstResidue : Fin 6 → Nat := six 1 9 7 15 33 39

private theorem firstMod : ∀ i : Fin 6, first % row i = firstResidue i := by decide

private theorem residuePairs : ∀ i : Fin 6, ∀ y : Fin 110,
    (firstResidue i + y.val % row i) % row i = 0 ↔
      y.val = low i ∨ y.val = high i := by decide

/-- The full incidence matrix, using zero-based offsets from the first slot. -/
theorem rowPairs (i : Fin 6) (y : Fin 110) :
    row i ∣ first + y.val ↔ y.val = low i ∨ y.val = high i := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, firstMod]
  exact residuePairs i y

private theorem tabulate {α : Type} (f : Fin 6 → α) (i : Fin 6) :
    six (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) i = f i := by
  obtain ⟨i, hi⟩ := i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | _ + 6 => omega

private def chosen (bits : Fin 6 → Bool) (i : Fin 6) : Nat :=
  if bits i then low i else high i

/-- All 64 choices of the six row endpoints have a repeated offset. -/
private theorem collision : ∀ a b c d e f : Bool, ∃ i j : Fin 6,
    i ≠ j ∧ chosen (six a b c d e f) i = chosen (six a b c d e f) j := by
  decide

theorem noSixRowMatching : ¬ ∃ f : Fin 6 → Fin 110, Function.Injective f ∧
    ∀ i, row i ∣ first + (f i).val := by
  intro ⟨f, injective, divides⟩
  let bits (i : Fin 6) := decide ((f i).val = low i)
  let table := six (bits 0) (bits 1) (bits 2) (bits 3) (bits 4) (bits 5)
  have represents (i : Fin 6) : chosen table i = (f i).val := by
    change (if table i then low i else high i) = (f i).val
    have hi : table i = bits i := tabulate bits i
    rw [hi]
    by_cases h : (f i).val = low i
    · simp [bits, h]
    · have h' := ((rowPairs i (f i)).mp (divides i)).resolve_left h
      simpa [bits, h] using h'.symm
  obtain ⟨i, j, different, equal⟩ :=
    collision (bits 0) (bits 1) (bits 2) (bits 3) (bits 4) (bits 5)
  exact different (injective (Fin.ext ((represents i).symm.trans (equal.trans (represents j)))))

/-- Elementary primality on the finite domain, using proper candidate divisors. -/
abbrev Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ t : Fin p, 2 ≤ t.val → ¬ t.val ∣ p
abbrev PrimeAtMost59 := {p : Fin 60 // Prime p.val}

private theorem rowIsPrime : ∀ i : Fin 6, row i < 60 ∧ Prime (row i) := by decide
private theorem rowDistinct : ∀ i j : Fin 6, row i = row j → i = j := by decide

private def asPrime (i : Fin 6) : PrimeAtMost59 :=
  ⟨⟨row i, (rowIsPrime i).1⟩, (rowIsPrime i).2⟩

/-- The obstruction applies to the full family of primes through 59. -/
theorem noPrimeMatching : ¬ ∃ f : PrimeAtMost59 → Fin 110, Function.Injective f ∧
    ∀ p, p.val.val ∣ first + (f p).val := by
  intro ⟨f, injective, divides⟩
  apply noSixRowMatching
  refine ⟨fun i => f (asPrime i), ?_, fun i => divides (asPrime i)⟩
  intro i j h
  exact rowDistinct i j (congrArg (fun p : PrimeAtMost59 => p.val.val) (injective h))

/-- A universal matching width for the primes through 59 must be at least 111 slots. -/
theorem widthAtLeast111 {H : Nat}
    (universal : ∀ start : Nat, ∃ f : PrimeAtMost59 → Fin H, Function.Injective f ∧
      ∀ p, p.val.val ∣ start + (f p).val) : 111 ≤ H := by
  by_cases enough : 111 ≤ H
  · exact enough
  · exfalso
    have bound : H ≤ 110 := by omega
    obtain ⟨f, injective, divides⟩ := universal first
    apply noPrimeMatching
    refine ⟨fun p => ⟨(f p).val, Nat.lt_of_lt_of_le (f p).isLt bound⟩, ?_, divides⟩
    intro p q same
    exact injective (Fin.ext (congrArg Fin.val same))

#print axioms rowPairs
#print axioms noSixRowMatching
#print axioms noPrimeMatching
#print axioms widthAtLeast111

end PrimeWidth59Obstruction
