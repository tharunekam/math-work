module

prelude
public import PeriodicMask
import Init.ByCases
import Init.Data.Nat.Lemmas
import Init.RCases

@[expose] public section

namespace A154258.PrimeMask

/-- At the start of a new interval only the residue of its offset affects divisibility. -/
def segmentMask (q start k : Nat) : Nat :=
  mask q k >>> (start % q)

theorem testBit_segmentMask {q start k i : Nat} (hq : 0 < q) :
    (segmentMask q start k).testBit i = true ↔
      q ∣ start + i ∧ start % q + i < q * 2^k := by
  simp only [segmentMask, Nat.testBit_shiftRight, testBit_mask q hq,
    Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]

/-- A prefix of length at least `width + q` handles every offset for a block of this width. -/
theorem testBit_segmentMask_of_lt {q start k i width : Nat} (hq : 0 < q)
    (hi : i < width) (hw : width + q ≤ q * 2^k) :
    (segmentMask q start k).testBit i = true ↔ q ∣ start + i := by
  have hrem := Nat.mod_lt start hq
  have hb : start % q + i < q * 2^k := Nat.lt_of_lt_of_le (by omega) hw
  rw [testBit_segmentMask hq, and_iff_left hb]

/-- Disjoint bitsets rule out a trial divisor at every selected position of the block. -/
theorem not_dvd_of_segment_disjoint {P q start k i width : Nat} (hq : 0 < q)
    (hi : i < width) (hw : width + q ≤ q * 2^k)
    (hdis : (P &&& segmentMask q start k) = 0) (hp : P.testBit i = true) :
    ¬ q ∣ start + i := by
  intro hd
  have hm := (testBit_segmentMask_of_lt hq hi hw).2 hd
  have hh := congrArg (fun n : Nat => n.testBit i) hdis
  simp [Nat.testBit_and, hp, hm] at hh

/-- Below the square of the trial cutoff, a marked number has no factorization
with both factors at least two. The mask exponent may vary with the divisor. -/
theorem no_nontrivial_product {P start width cutoff i : Nat} (hi : i < width)
    (hcut : start + width ≤ cutoff * cutoff) (hp : P.testBit i = true)
    (hchecks : ∀ q, 2 ≤ q → q < cutoff →
      ∃ k, width + q ≤ q * 2^k ∧ (P &&& segmentMask q start k) = 0)
    {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) : a * b ≠ start + i := by
  intro he
  have reject (q : Nat) (hq : 2 ≤ q) (hqc : q < cutoff) : ¬ q ∣ start + i := by
    obtain ⟨k, hw, hd⟩ := hchecks q hq hqc
    exact not_dvd_of_segment_disjoint (by omega) hi hw hd hp
  by_cases hac : a < cutoff
  · exact reject a ha hac (he ▸ Nat.dvd_mul_right a b)
  · by_cases hbc : b < cutoff
    · exact reject b hb hbc (he ▸ Nat.dvd_mul_left b a)
    · have hlarge := Nat.mul_le_mul (Nat.le_of_not_gt hac) (Nat.le_of_not_gt hbc)
      omega

end A154258.PrimeMask

#print axioms A154258.PrimeMask.testBit_segmentMask
#print axioms A154258.PrimeMask.testBit_segmentMask_of_lt
#print axioms A154258.PrimeMask.not_dvd_of_segment_disjoint
#print axioms A154258.PrimeMask.no_nontrivial_product
