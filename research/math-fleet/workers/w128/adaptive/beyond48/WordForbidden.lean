import IntervalSearch

namespace FourTermInterval.DensitySweep

/-- Bit a of the unshifted intersection witnesses three terms with spacing d.
After shifting the fourth term has its own bit set. -/
def fourthTerms (known d : Nat) : Nat :=
  (known &&& (known >>> d) &&& (known >>> (2*d))) <<< (3*d)

def forbiddenWord (known : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => forbiddenWord known d ||| fourthTerms known (d+1)

def clearWord (available removed : Nat) : Nat :=
  available ^^^ (available &&& removed)

abbrev KnownWord (s : Nat → Bool) (word : Nat) := ∀ i, word.testBit i=true → s i=true

theorem fourth_impossible {s : Nat → Bool} {n word d x : Nat} (free : Free s n)
    (known : KnownWord s word) (pos : 0<d) (inside : x<n) (selected : s x=true) :
    (fourthTerms word d).testBit x = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [fourthTerms,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight,
    Bool.and_eq_true,decide_eq_true_eq] at bad
  obtain ⟨room,⟨⟨first,sec⟩,third⟩⟩ := bad
  let a := x-3*d
  have last : a+3*d=x := by dsimp [a]; omega
  apply free a d pos (by omega) (known _ first)
  · exact known _ (by simpa only [a,Nat.add_comm d (x-3*d)] using sec)
  · exact known _ (by simpa only [a,Nat.add_comm (2*d) (x-3*d)] using third)
  · exact last ▸ selected

theorem forbidden_impossible {s : Nat → Bool} {n word x : Nat} (free : Free s n)
    (known : KnownWord s word) (inside : x<n) (selected : s x=true) (upTo : Nat) :
    (forbiddenWord word upTo).testBit x=false := by
  induction upTo with
  | zero => simp [forbiddenWord]
  | succ d ih => simp only [forbiddenWord,Nat.testBit_or,ih,Bool.false_or]
                 exact fourth_impossible free known (by omega) inside selected

theorem clearWord_keeps {available skip i : Nat} (present : available.testBit i=true)
    (permitted : skip.testBit i=false) : (clearWord available skip).testBit i=true := by
  simp [clearWord,Nat.testBit_xor,Nat.testBit_and,present,permitted]

theorem allowedWord_keeps {s : Nat → Bool} {n word i available : Nat} (free : Free s n)
    (known : KnownWord s word) (inside : i<n) (selected : s i=true)
    (present : available.testBit i=true) (upTo : Nat) :
    (clearWord available (forbiddenWord word upTo)).testBit i=true :=
  clearWord_keeps present (forbidden_impossible free known inside selected upTo)

theorem known_add {s : Nat → Bool} {word i : Nat} (prior : KnownWord s word) (yes : s i=true) :
    KnownWord s (word ||| 2^i) := by
  intro j hj
  simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hj
  rcases hj with h | h
  · exact prior j h
  · subst j; exact yes

#print axioms allowedWord_keeps
#print axioms known_add
end FourTermInterval.DensitySweep
