import WitnessRows
import Mathlib.Data.Nat.Digits.Defs

/-! A carry-free integer square evaluates every ordered two-sum row of a finite set.
When `B = 2^w`, the final extraction is just one shift and one bitwise mask. -/

open AdditiveCombinatorics Finset

namespace Erdos66Certificates

/-- One base-`B` place for each member of the finite support. -/
def packedSupport (S : Finset ℕ) (B : ℕ) : ℕ := ∑ a ∈ S, B ^ a

private theorem ofDigits_map_range (B : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    Nat.ofDigits B ((List.range k).map f) = ∑ i ∈ range k, f i * B ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, Finset.sum_range_succ, ih]
    simp [Nat.mul_comm]

private theorem range_digit (B : ℕ) (hpos : 0 < B) (f : ℕ → ℕ)
    (hf : ∀ i, f i < B) (k n : ℕ) (hn : n < k) :
    ((∑ i ∈ range k, f i * B ^ i) / B ^ n) % B = f n := by
  let digits := (List.range k).map f
  have hbounded (x : ℕ) (hx : x ∈ digits) : x < B := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hf i
  have hlen : n < digits.length := by simpa [digits] using hn
  have hvalue : digits[n] = f n := by simp [digits]
  rw [← ofDigits_map_range]
  change (Nat.ofDigits B digits / B ^ n) % B = f n
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop n hpos digits hbounded,
      List.drop_eq_getElem_cons hlen, Nat.ofDigits_cons, Nat.add_mul_mod_self_left,
      hvalue, Nat.mod_eq_of_lt (hf n)]

/-- The `n`th digit of the square is precisely the registered ordered count.
This includes the empty support and rows outside the support of the square. -/
theorem packed_square_digit (S : Finset ℕ) (B n : ℕ) (hB : S.card < B) :
    (packedSupport S B ^ 2 / B ^ n) % B = sumRep (S : Set ℕ) n := by
  classical
  let k := n + 2 * S.sup id + 1
  have maps (p : ℕ × ℕ) (hp : p ∈ S ×ˢ S) : p.1 + p.2 ∈ range k := by
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    have h₁ : p.1 ≤ S.sup id := Finset.le_sup (f := id) hp₁
    have h₂ : p.2 ≤ S.sup id := Finset.le_sup (f := id) hp₂
    apply Finset.mem_range.mpr
    dsimp [k]
    omega
  have fiber (i : ℕ) : ((S ×ˢ S).filter (fun p => p.1 + p.2 = i)).card =
      sumRep (S : Set ℕ) i := by
    rw [sumRep_def]
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_coe]
    tauto
  have square : packedSupport S B ^ 2 = ∑ i ∈ range k, sumRep (S : Set ℕ) i * B ^ i := by
    calc
      packedSupport S B ^ 2 = ∑ p ∈ S ×ˢ S, B ^ (p.1 + p.2) := by
        simp only [packedSupport, pow_two, Finset.sum_product, pow_add,
          Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        exact Nat.mul_comm _ _
      _ = _ := by
        have h := Finset.sum_fiberwise_of_maps_to' (g := fun p : ℕ × ℕ => p.1 + p.2)
          maps (fun i => B ^ i)
        simpa [Finset.sum_const, nsmul_eq_mul, fiber] using h.symm
  have hsmall (i : ℕ) : sumRep (S : Set ℕ) i < B := by
    rw [sumRep_finset_row]
    exact lt_of_le_of_lt (Finset.card_filter_le _ _) hB
  rw [square]
  apply range_digit B (by omega) _ hsmall k n
  dsimp [k]
  omega

/-- A verifier may store the square as a single numeral and use bit operations. -/
theorem packed_square_bits (S : Finset ℕ) (w n : ℕ) (h : S.card < 2 ^ w) :
    ((packedSupport S (2 ^ w) ^ 2 >>> (w * n)) &&& (2 ^ w - 1)) =
      sumRep (S : Set ℕ) n := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  exact packed_square_digit S (2 ^ w) n h

end Erdos66Certificates

#print axioms Erdos66Certificates.packed_square_digit
#print axioms Erdos66Certificates.packed_square_bits
