import Mathlib.Data.Nat.Bitwise

/-! Soundness of the packed Boolean-window primitives. This file proves generic
helpers only. It does not assert closure of a Green14 board. -/

namespace Green14Packed

structure Window where
  every : Nat
  almost : Nat

def AllAt (bits step count index : Nat) : Prop :=
  ∀ j, j < count → bits.testBit (index + j * step) = true

def AlmostAt (bits step count index : Nat) : Prop :=
  ∃ k, k < count ∧
    ∀ j, j < count → j ≠ k → bits.testBit (index + j * step) = true

structure WindowCorrect (bits step count : Nat) (w : Window) : Prop where
  every : ∀ i, w.every.testBit i = true → AllAt bits step count i
  almost : ∀ i, w.almost.testBit i = true → AlmostAt bits step count i

def combine (left right : Window) (shift : Nat) : Window :=
  ⟨left.every &&& (right.every >>> shift),
   (left.almost &&& (right.every >>> shift)) |||
     (left.every &&& (right.almost >>> shift))⟩

theorem shifted_index {m j : Nat} (h : m ≤ j) (i step : Nat) :
    (i + m * step) + (j - m) * step = i + j * step := by
  calc
    (i + m * step) + (j - m) * step = i + (m + (j - m)) * step := by
      rw [Nat.add_mul]
      omega
    _ = i + j * step := by rw [Nat.add_sub_of_le h]

theorem singleton_correct (bits cover step : Nat) :
    WindowCorrect bits step 1 ⟨bits, cover⟩ := by
  constructor
  · intro i hi j hj
    have : j = 0 := by omega
    subst j
    simpa using hi
  · intro i _
    refine ⟨0, by omega, ?_⟩
    intro j hj hne
    omega

theorem combine_correct {bits step m n : Nat} {left right : Window}
    (hl : WindowCorrect bits step m left)
    (hr : WindowCorrect bits step n right) :
    WindowCorrect bits step (m + n) (combine left right (m * step)) := by
  constructor
  · intro i hi j hj
    simp only [combine, Nat.testBit_and, Nat.testBit_shiftRight,
      Bool.and_eq_true] at hi
    by_cases hleft : j < m
    · exact hl.every i hi.1 j hleft
    · have hmj : m ≤ j := by omega
      have hright : j - m < n := by omega
      have h := hr.every (i + m * step)
        (by simpa only [Nat.add_comm] using hi.2) (j - m) hright
      simpa only [shifted_index hmj i step] using h
  · intro i hi
    simp only [combine, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight,
      Bool.or_eq_true, Bool.and_eq_true] at hi
    rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨k, hk, hrest⟩ := hl.almost i ha
      refine ⟨k, by omega, ?_⟩
      intro j hj hne
      by_cases hleft : j < m
      · exact hrest j hleft hne
      · have hmj : m ≤ j := by omega
        have h := hr.every (i + m * step)
          (by simpa only [Nat.add_comm] using hb) (j - m) (by omega)
        simpa only [shifted_index hmj i step] using h
    · obtain ⟨k, hk, hrest⟩ := hr.almost (i + m * step)
        (by simpa only [Nat.add_comm] using hb)
      refine ⟨m + k, by omega, ?_⟩
      intro j hj hne
      by_cases hleft : j < m
      · exact hl.every i ha j hleft
      · have hmj : m ≤ j := by omega
        have h := hrest (j - m) (by omega) (by omega)
        simpa only [shifted_index hmj i step] using h

def window15 (bits cover step : Nat) : Window :=
  let w1 : Window := ⟨bits, cover⟩
  let w2 := combine w1 w1 step
  let w4 := combine w2 w2 (2 * step)
  let w8 := combine w4 w4 (4 * step)
  let w12 := combine w8 w4 (8 * step)
  let w14 := combine w12 w2 (12 * step)
  combine w14 w1 (14 * step)

theorem window15_correct (bits cover step : Nat) :
    WindowCorrect bits step 15 (window15 bits cover step) := by
  have h1 := singleton_correct bits cover step
  have h2 := combine_correct h1 h1
  have h4 := combine_correct h2 h2
  have h8 := combine_correct h4 h4
  have h12 := combine_correct h8 h4
  have h14 := combine_correct h12 h2
  have h15 := combine_correct h14 h1
  simpa only [window15, one_mul, Nat.reduceAdd] using h15

theorem almost_forces {bits step index : Nat}
    (window : AlmostAt bits step 15 index)
    (color : Fin 15 → Bool)
    (blueSound : ∀ j : Fin 15,
      bits.testBit (index + j.val * step) = true → color j = false)
    (someRed : ∃ j : Fin 15, color j = true)
    (t : Fin 15)
    (notBlue : bits.testBit (index + t.val * step) = false) :
    color t = true := by
  obtain ⟨k, hk, others⟩ := window
  have ht : t.val = k := by
    by_contra hne
    have hb := others t.val t.isLt hne
    rw [notBlue] at hb
    contradiction
  obtain ⟨j, hj⟩ := someRed
  have hjk : j.val = k := by
    by_contra hne
    have hb := blueSound j (others j.val j.isLt hne)
    rw [hb] at hj
    contradiction
  have he : j = t := Fin.ext (hjk.trans ht.symm)
  simpa only [he] using hj

def spread (bits shift : Nat) : Nat := bits ||| (bits <<< shift)

def SpreadCorrect (anchors step bound bits : Nat) : Prop :=
  ∀ i, bits.testBit i = true →
    ∃ t, t ≤ bound ∧ t * step ≤ i ∧ anchors.testBit (i - t * step) = true

theorem spread_base (anchors step : Nat) : SpreadCorrect anchors step 0 anchors := by
  intro i hi
  refine ⟨0, by omega, by simp, ?_⟩
  simpa using hi

theorem spread_correct {anchors step bound bits : Nat}
    (h : SpreadCorrect anchors step bound bits) (m : Nat) :
    SpreadCorrect anchors step (bound + m) (spread bits (m * step)) := by
  intro i hi
  simp only [spread, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at hi
  rcases hi with hi | ⟨hmi, hi⟩
  · obtain ⟨t, ht, hti, ha⟩ := h i hi
    exact ⟨t, by omega, hti, ha⟩
  · obtain ⟨t, ht, hti, ha⟩ := h (i - m * step) hi
    refine ⟨t + m, by omega, ?_, ?_⟩
    · rw [Nat.add_mul]
      omega
    · simpa only [Nat.sub_sub, Nat.add_mul, Nat.add_comm] using ha

def expand15 (anchors step : Nat) : Nat :=
  let x1 := spread anchors step
  let x2 := spread x1 (2 * step)
  let x4 := spread x2 (4 * step)
  spread x4 (7 * step)

theorem expand15_correct (anchors step : Nat) :
    SpreadCorrect anchors step 14 (expand15 anchors step) := by
  have h0 := spread_base anchors step
  have h1 := spread_correct h0 1
  have h3 := spread_correct h1 2
  have h7 := spread_correct h3 4
  have h14 := spread_correct h7 7
  simpa only [expand15, one_mul, Nat.reduceAdd] using h14

end Green14Packed

#check (Green14Packed.window15_correct : forall bits cover step : Nat,
  Green14Packed.WindowCorrect bits step 15 (Green14Packed.window15 bits cover step))
#check (Green14Packed.expand15_correct : forall anchors step : Nat,
  Green14Packed.SpreadCorrect anchors step 14 (Green14Packed.expand15 anchors step))
#print axioms Green14Packed.window15_correct
#print axioms Green14Packed.expand15_correct
#print axioms Green14Packed.almost_forces
