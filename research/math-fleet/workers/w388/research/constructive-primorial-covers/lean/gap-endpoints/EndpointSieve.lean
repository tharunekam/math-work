prelude
import BitCover

namespace W388EndpointSieve
open W388BitCover

/-- A row supplies a divisor of the tested position which divides neither
    endpoint. A single Boolean check verifies both endpoint residues. -/
def rowsValid (offset a b : Nat) : Rows → Bool
  | .one p r _ => decide ((offset+r)%p=0 ∧ a%p≠0 ∧ b%p≠0)
  | .merge l r => rowsValid offset a b l && rowsValid offset a b r

theorem not_dvd_at {offset a b n : Nat} (rows : Rows)
    (good : rowsValid offset a b rows=true) (bit : rows.mask.testBit n=true) :
    (¬ (offset+n) ∣ a) ∧ ¬ (offset+n) ∣ b := by
  induction rows with
  | one p r k =>
    simp only [rowsValid, decide_eq_true_eq] at good
    simp only [Rows.mask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at bit
    have hit := Nat.dvd_add (Nat.dvd_of_mod_eq_zero good.1) (lattice_sound bit.2)
    have eq : offset+r+(n-r)=offset+n := by omega
    rw [eq] at hit
    exact ⟨fun h => good.2.1 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hit h)),
           fun h => good.2.2 (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hit h))⟩
  | merge l r hl hr =>
    simp only [rowsValid, Bool.and_eq_true] at good
    simp only [Rows.mask, Nat.testBit_or, Bool.or_eq_true] at bit
    rcases bit with l | r
    · exact hl good.1 l
    · exact hr good.2 r

theorem unit_block (offset width a b : Nat) (rows : Rows)
    (good : rowsValid offset a b rows=true)
    (covered : rows.mask &&& intervalMask width=intervalMask width) :
    ∀ d, offset+1 ≤ d → d < offset+1+width → (¬ d ∣ a) ∧ ¬ d ∣ b := by
  intro d lo hi
  let n := d - offset
  have hpos : 1 ≤ n := by dsimp [n]; omega
  have hmax : n ≤ width := by dsimp [n]; omega
  have wanted : (intervalMask width).testBit n = true := by
    simp only [intervalMask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hpos, by omega⟩
  have both := congrArg (fun v : Nat => v.testBit n) covered
  change (rows.mask &&& intervalMask width).testBit n = (intervalMask width).testBit n at both
  rw [Nat.testBit_and,wanted] at both
  simp only [Bool.and_eq_true] at both
  have result := not_dvd_at rows good both.1
  have eq : offset+n=d := by dsimp [n]; omega
  rwa [eq] at result

theorem join {P : Nat → Prop} {start mid finish : Nat}
    (left : ∀ d, start ≤ d → d < mid → P d)
    (right : ∀ d, mid ≤ d → d < finish → P d) :
    ∀ d, start ≤ d → d < finish → P d := by
  intro d lo hi
  rcases Nat.lt_or_ge d mid with lt | ge
  · exact left d lo lt
  · exact right d ge hi

#print axioms not_dvd_at
#print axioms unit_block
#print axioms join

end W388EndpointSieve
