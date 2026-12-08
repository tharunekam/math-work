module
prelude
public import H2PartitionBounds
import all H2PartitionBounds
public section

namespace OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.PairCover

/-- The two final sites of a progression cannot both be chosen when its first two sites are known. -/
def edge (word p d : Nat) : Bool :=
  decide (0 < d ∧ 2*d ≤ p ∧ p+d < 90) &&
    (word.testBit (p-2*d) && word.testBit (p-d))

theorem incompatible {s : Nat → Bool} {word p d : Nat} (free : Free s 90)
    (positive : ∀ j, word.testBit j = true → s j = true) (valid : edge word p d = true)
    (first : s p = true) : s (p+d) = false := by
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨hd,start,room⟩,left,second⟩ := valid
  apply Bool.eq_false_iff.mpr
  intro last
  have step₁ : p-2*d+d = p-d := by omega
  have step₂ : p-2*d+2*d = p := by omega
  have step₃ : p-2*d+3*d = p+d := by omega
  exact free (p-2*d) d hd (by omega) (positive _ left)
    (by simpa only [step₁] using positive _ second)
    (by simpa only [step₂] using first)
    (by simpa only [step₃] using last)

theorem add_dark {s : Nat → Bool} {no i : Nat}
    (off : ∀ j, no.testBit j = true → s j = false) (dark : s i = false) :
    ∀ j, (no ||| 2^i).testBit j = true → s j = false := by
  intro j hit
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at hit
  rcases hit with old | same
  · exact off _ old
  · subst j
    exact dark

/-- Every leaf uses the original certified interval partition after one endpoint from each pair is excluded. -/
def check (word no b : Nat) (pieces : List Nat) : List (Nat × Nat) → Bool
  | [] => decide (charge word no 45 pieces ≤ b)
  | (p,d) :: rest =>
    edge word p d && (check word (no ||| 2^p) b pieces rest &&
      check word (no ||| 2^(p+d)) b pieces rest)

theorem sound {s : Nat → Bool} {word b : Nat} (free : Free s 90)
    (positive : ∀ j, word.testBit j = true → s j = true)
    (pieces : List Nat) (width : pieces.sum = 45) (edges : List (Nat × Nat)) :
    ∀ no : Nat, (∀ j, no.testBit j = true → s j = false) →
      check word no b pieces edges = true → count s 45 45 ≤ b := by
  induction edges with
  | nil =>
    intro no off pass
    have total := charge_sound (yes := word) (no := no) free positive off 45 pieces (by omega)
    rw [width] at total
    exact Nat.le_trans total (of_decide_eq_true pass)
  | cons e es ih =>
    obtain ⟨p,d⟩ := e
    intro no off pass
    simp only [check,Bool.and_eq_true] at pass
    by_cases chosen : s p = true
    · exact ih _ (add_dark off (incompatible free positive pass.1 chosen)) pass.2.2
    · exact ih _ (add_dark off (Bool.eq_false_iff.mpr chosen)) pass.2.1

theorem certified {s : Nat → Bool} {word b : Nat} (pieces : List Nat)
    (width : pieces.sum = 45) (edges : List (Nat × Nat))
    (pass : check word 0 b pieces edges = true) (free : Free s 90) (held : Known s word) :
    count s 45 45 ≤ b :=
  sound free (fun j hit => (held j hit).2) pieces width edges 0 (by simp) pass

end OMA.Erdos142P23.FourTermInterval.Portable23.PartitionBounds.PairCover
