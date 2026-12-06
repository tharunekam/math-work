import PrimeCompression
import Mathlib.NumberTheory.Chebyshev

/-! A quantitative prime reserve for the canonical comparison along integer powers.
The only prime-counting input is Mathlib's elementary Chebyshev lower bound. -/

namespace WheelPrimeCompression

open scoped Nat.Prime

/-- A wide power band contains at least as many primes as the old integer cutoff.
The nonoptimal factor eight keeps the proof elementary and effective. -/
theorem primes_in_power_band (t a : ℕ) (large : 8*(a+2) < t) :
    t^a ≤ ((t^(a+2)).primesLE \ (t^a).primesLE).card := by
  let N := t^(a+2)
  let U := t^a
  have tp : 1 < t := by omega
  have up : 0 < U := Nat.pow_pos (by omega : 0<t)
  have factor : N = U*t^2 := by simp only [N,U,pow_add]
  have twoN : 2 ≤ N := by
    have lower := Nat.pow_le_pow_right (by omega : 0<t) (show 1 ≤ a+2 by omega)
    exact (show 2 ≤ t^1 by rw [pow_one]; omega).trans lower
  have posN : 0 < (N : ℝ) := by exact_mod_cast (show 0<N by omega)
  have bigN : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast twoN
  have positiveT : 0 < (t : ℝ) := by exact_mod_cast (show 0<t by omega)
  have oneU : (1 : ℝ) ≤ (U : ℝ) := by exact_mod_cast up
  have logtwo : (1/2 : ℝ) ≤ Real.log 2 := by
    have b := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
    norm_num at b ⊢
    exact b
  have logN : Real.log (N : ℝ) ≤ ((a:ℝ)+2)*(t:ℝ) := by
    have rt := (Real.log_le_sub_one_of_pos positiveT).trans (by linarith : (t:ℝ)-1≤t)
    dsimp [N]
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    exact mul_le_mul_of_nonneg_left rt (by positivity)
  have shifted : Real.log ((N : ℝ)+1) ≤ 2*Real.log (N:ℝ) := by
    calc
      Real.log ((N:ℝ)+1) ≤ Real.log ((N:ℝ)^2) :=
        Real.log_le_log (by positivity) (by nlinarith [sq_nonneg ((N:ℝ)-1)])
      _ = 2 * Real.log (N:ℝ) := by norm_num [Real.log_pow]
  have lower : (N : ℝ)*Real.log 2 - Real.log ((N:ℝ)+1) ≤
      (N.primeCounting : ℝ)*Real.log (N:ℝ) :=
    (Chebyshev.psi_ge N).trans (Chebyshev.psi_le_primeCounting_mul_log N)
  have many : 2*U ≤ N.primeCounting := by
    by_contra! few
    have upper : (N.primeCounting:ℝ)+2 ≤ 4*(U:ℝ) := by
      have cf : (N.primeCounting:ℝ) < 2*(U:ℝ) := by exact_mod_cast few
      linarith
    have mult := mul_le_mul upper logN (Real.log_nonneg (by linarith : (1:ℝ)≤N))
      (by positivity : (0:ℝ)≤4*(U:ℝ))
    have half := mul_le_mul_of_nonneg_left logtwo posN.le
    have fac : (N:ℝ) = (U:ℝ)*(t:ℝ)^2 := by exact_mod_cast factor
    have strictNat : 8*(a+2)<t := large
    have strict : 8*((a:ℝ)+2)<(t:ℝ) := by exact_mod_cast strictNat
    have forbidden := mul_lt_mul_of_pos_left
      (mul_lt_mul_of_pos_right strict positiveT) (by linarith : 0<(U:ℝ))
    nlinarith only [mult,lower,shifted,half,fac,forbidden]
  have small : U.primesLE.card ≤ U := by
    rw [Nat.primesLE_eq_filter_Ioc_zero]
    simpa using (Finset.card_filter_le (Finset.Ioc 0 U) Nat.Prime)
  have diff := Finset.card_le_card_sdiff_add_card (s := N.primesLE) (t := U.primesLE)
  rw [Nat.primesLE_card_eq_primeCounting] at diff
  change U ≤ (N.primesLE \ U.primesLE).card
  omega

/-- Finite power-grid version of the near-linear implication. It is uniform over all
k below t^r, so rounding k to the next perfect power only changes a constant. -/
theorem jacobsthal_on_power_grid (t r k : ℕ) (large : 8*(r+6) < t) (size : k ≤ t^r)
    (y : Erdos687.Y (t^(r+6)) ≤ t^(r+7)) :
    Erdos970.jacobsthalFunction k ≤ t^(r+7)+1 := by
  let u := t^(r+4)
  let z := t^(r+6)
  let R := z.primesLE \ u.primesLE
  have tp : 1 < t := by omega
  have up : 0 < u := Nat.pow_pos (by omega : 0<t)
  have order : u ≤ z := Nat.pow_le_pow_right (by omega : 0<t) (by omega : r+4≤r+6)
  have reserve : u ≤ R.card := by
    exact primes_in_power_band t (r+4) large
  have fresh (q : ℕ) (mem : q ∈ R) : u < q ∧ q ≤ z ∧ q.Prime := by
    obtain ⟨upper,lower⟩ := Finset.mem_sdiff.mp mem
    obtain ⟨qz,hq⟩ := Nat.mem_primesLE.mp upper
    refine ⟨?_,qz,hq⟩
    by_contra! qu
    exact lower (Nat.mem_primesLE.mpr ⟨qu,hq⟩)
  have num : Erdos687.Y z ≤ t^3*u := by
    exact y.trans_eq (by dsimp [u]; rw [← pow_add]; congr 1; omega)
  have quo : Erdos687.Y z/(u+1) ≤ t^3 := by
    apply (Nat.div_le_iff_le_mul (by omega : 0<u+1)).mpr
    calc Erdos687.Y z ≤ t^3*u := num
      _ ≤ t^3*(u+1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ t^3*(u+1)+(u+1)-1 := by omega
  have step : t^3+1 ≤ t^4 := Nat.pow_lt_pow_right tp (by decide : 3<4)
  have cap : k*(Erdos687.Y z/(u+1)+1) ≤ R.card := by
    apply le_trans _ reserve
    calc k*(Erdos687.Y z/(u+1)+1) ≤ t^r*(t^3+1) :=
            Nat.mul_le_mul size (by omega)
      _ ≤ t^r*t^4 := Nat.mul_le_mul_left _ step
      _ = u := (pow_add t r 4).symm
  exact (jacobsthal_le_of_reserve order fresh cap).trans (Nat.add_le_add_right y 1)

#print axioms primes_in_power_band
#print axioms jacobsthal_on_power_grid

end WheelPrimeCompression
