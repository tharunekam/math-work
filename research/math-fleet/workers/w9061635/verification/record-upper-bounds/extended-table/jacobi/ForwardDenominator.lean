import ForwardSum

namespace WilsonOneSided
open Finset

/-- Clear the common denominator of a forward subset sum. The result is an
ordinary positive integer j, with a signed equality retaining its exact residue. -/
theorem clear_forward_denominator {ι : Type*} (T : Finset ι) (x : ι → ℝ) (A : ι → ℕ)
    {K M : ℕ} (Kpos : 0 < K) (Mpos : 0 < M)
    (scale : ∀ i ∈ T,(A i:ℝ) = (M:ℝ)*x i) (z : ℤ)
    (pos : 0 < (∑ i ∈ T,x i)-z) (small : (∑ i ∈ T,x i)-z ≤ 1/(K:ℝ)) :
    ∃ j : ℕ, 0 < j ∧ K*j ≤ M ∧
      ((∑ i ∈ T,A i : ℕ):ℤ) - j = z*(M:ℤ) := by
  let v : ℤ := ((∑ i ∈ T,A i : ℕ):ℤ) - z*(M:ℤ)
  have Kreal : 0 < (K:ℝ) := by exact_mod_cast Kpos
  have Mreal : 0 < (M:ℝ) := by exact_mod_cast Mpos
  have total : (∑ i ∈ T,(A i:ℝ))=(M:ℝ)*(∑ i ∈ T,x i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl scale
  have value : (v:ℝ)=(M:ℝ)*((∑ i ∈ T,x i)-z) := by
    dsimp [v]
    push_cast
    rw [total]
    ring
  have positive : 0 < v := by
    have r : 0 < (v:ℝ) := by rw [value]; exact mul_pos Mreal pos
    exact_mod_cast r
  have cap : (K:ℝ)*(v:ℝ) ≤ (M:ℝ) := by
    have h := (le_div_iff₀ Kreal).mp small
    rw [value]
    calc
      _ = (M:ℝ)*(((∑ i ∈ T,x i)-z)*(K:ℝ)) := by ring
      _ ≤ (M:ℝ)*1 := mul_le_mul_of_nonneg_left h Mreal.le
      _ = _ := mul_one _
  let j := v.toNat
  have castJ : (j:ℤ)=v := Int.toNat_of_nonneg positive.le
  have jpos : 0 < j := Int.toNat_pos.mpr positive
  have jbound : K*j ≤ M := by
    have ci : (K:ℤ)*j ≤ M := by rw [castJ]; exact_mod_cast cap
    exact_mod_cast ci
  refine ⟨j,jpos,jbound,?_⟩
  rw [castJ]
  dsimp [v]
  ring

/-- A common prime modulus reduces an integer equality for the cleared
denominator to the original zero/one coordinates. -/
theorem prime_coordinate_transfer {M D j y p : ℕ} (pM : p ∣ M) (z : ℤ)
    (equal : (y:ℤ)-j=z*(M:ℤ)) (large : 1 ≤ j*D)
    (coord : y*D ≡ 0 [MOD p] ∨ y*D ≡ 1 [MOD p]) :
    p ∣ (j*D-1)*(j*D) := by
  have pd : (p:ℤ) ∣ (M:ℤ) := by exact_mod_cast pM
  have eqI : (j:ℤ) ≡ (y:ℤ) [ZMOD (p:ℤ)] := Int.modEq_iff_dvd.mpr
    (by rw [equal]; exact dvd_mul_of_dvd_right pd z)
  have eqN : j ≡ y [MOD p] := Int.natCast_modEq_iff.mp eqI
  have mul := eqN.mul_right D
  rcases coord with h | h
  · exact dvd_mul_of_dvd_right (Nat.modEq_zero_iff_dvd.mp (mul.trans h)) _
  · have first := (Nat.modEq_iff_dvd' large).mp (mul.trans h).symm
    exact dvd_mul_of_dvd_left first _

#print axioms clear_forward_denominator
#print axioms prime_coordinate_transfer
end WilsonOneSided
