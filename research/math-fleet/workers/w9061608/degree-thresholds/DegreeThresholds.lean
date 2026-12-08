import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

namespace W402.DegreeThresholds

private def ones : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, x => x%2 + ones w (x/2)

private theorem ones_zero (w : Nat) : ones w 0 = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [ones] using ih

private theorem half_and (x y : Nat) : (x &&& y)/2 = x/2 &&& (y/2) := by
  have h := Nat.shiftRight_and_distrib (a:=x) (b:=y) (i:=1)
  simpa only [Nat.shiftRight_eq_div_pow, Nat.pow_one] using h

private theorem ones_clear (w x : Nat) (pos : x ≠ 0) (bound : x < 2^w) :
    ones w (x &&& (x-1)) + 1 = ones w x := by
  induction w generalizing x with
  | zero => simp at bound; omega
  | succ w ih =>
    have half : x/2 < 2^w := by rw [Nat.pow_succ] at bound; omega
    have low : (x &&& (x-1)) % 2 = 0 := by
      apply Classical.byContradiction
      intro miss
      have odd : (x &&& (x-1)) % 2 = 1 := by omega
      have pair := Nat.and_mod_two_eq_one.mp odd
      omega
    rw [ones, ones, low, Nat.zero_add, half_and]
    by_cases odd : x%2 = 1
    · have halves : (x-1)/2 = x/2 := by omega
      rw [halves, Nat.and_self, odd]
      omega
    · have halves : (x-1)/2 = x/2-1 := by omega
      have done := ih (x/2) (by omega) half
      rw [halves]
      omega

def enough : Nat → Nat → Bool
  | 0, _ => true
  | k+1, word => (word != 0) && enough k (word &&& (word-1))

/-- Cardinality of the vertices selected by the low bits of an incidence row. -/
theorem card_bits (width word : Nat) :
    (Finset.univ.filter (fun v : Fin width => word.testBit v.val = true)).card = ones width word := by
  induction width generalizing word with
  | zero => simp [ones]
  | succ width ih =>
    rw [Fin.card_filter_univ_succ']
    simp only [Fin.val_zero, Fin.val_succ, Nat.testBit_succ]
    rw [ih, ones]
    have low : (if word.testBit 0 = true then 1 else 0) = word % 2 := by
      by_cases odd : word % 2 = 1
      · simp [Nat.testBit_zero, odd]
      · have even : word % 2 = 0 := by omega
        simp [Nat.testBit_zero, even]
    exact congrArg (fun x : Nat => x + ones width (word / 2)) low

private theorem enough_ones (k width word : Nat) (cap : word < 2^width) :
    enough k word = true ↔ k ≤ ones width word := by
  induction k generalizing word with
  | zero => simp [enough]
  | succ k ih =>
    by_cases zero : word = 0
    · subst word; simp [enough, ones_zero]
    · have bit := ones_clear width word zero cap
      have smaller : word &&& (word-1) < 2^width := Nat.lt_of_le_of_lt Nat.and_le_left cap
      have nz : (word != 0) = true := by simp [zero]
      rw [enough, nz, Bool.true_and, ih _ smaller]
      omega

/-- A degree threshold needs one deletion per required neighbor, independently of board order. -/
theorem enough_iff_card (width word k : Nat) (cap : word < 2^width) :
    enough k word = true ↔ k ≤ (Finset.univ.filter (fun v : Fin width => word.testBit v.val = true)).card := by
  rw [card_bits]
  exact enough_ones k width word cap

/-- The incidence row meets a marked or high-degree set exactly when a vertex witnesses both bits. -/
theorem intersects_iff (row marked : Nat) :
    row &&& marked ≠ 0 ↔ ∃ v : Nat, row.testBit v = true ∧ marked.testBit v = true := by
  constructor
  · intro different
    obtain ⟨v, hit⟩ := Nat.exists_testBit_ne_of_ne different
    refine ⟨v, ?_⟩
    cases hr : row.testBit v <;> cases hm : marked.testBit v <;> simp_all [Nat.testBit_and]
  · rintro ⟨v, hr, hm⟩ eq
    have h := congrArg (fun x : Nat => x.testBit v) eq
    change (row &&& marked).testBit v = (0 : Nat).testBit v at h
    simp [Nat.testBit_and, hr, hm] at h

end W402.DegreeThresholds

#print axioms W402.DegreeThresholds.card_bits
#print axioms W402.DegreeThresholds.enough_iff_card
#print axioms W402.DegreeThresholds.intersects_iff
