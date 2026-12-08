import lemmas.PrimitiveDepthOne
import lemmas.PrimitiveFinite
import lemmas.PrimitiveCrtBudget

namespace PrimitiveSelector

/-- The period in the depth-k selector. -/
def selectorPeriod (k : Nat) : Nat := 2*5^(2*k-1)

/-- The full arithmetic conclusion at depth k: the input lies in its size
shell, has the specified 5-adic digit, admits the explicit alternative
representation, and admits no first-root-one representation. -/
def FailedSelectorAt (k n x y : Nat) : Prop :=
  n%8=7 ∧ 9^(selectorPeriod k) ≤ n ∧ n < 9^(25*selectorPeriod k) ∧
  (n-1)%5^(2*k+1)=25^k ∧
  n = (2^0*3^1)^2 + (2^0*5^0)^2 + x^2 + y^2 ∧
  ∀ c d u v : Nat, n ≠ 1+(2^c*5^d)^2+u^2+v^2

/-- The recorded digit is sufficient to recover the exact 5-adic order. -/
theorem exact_five_order {k n : Nat} (hr : (n-1)%5^(2*k+1)=25^k) :
    5^(2*k) ∣ n-1 ∧ ¬ 5^(2*k+1) ∣ n-1 := by
  have hpow : 5^(2*k)=25^k := by rw [Nat.pow_mul]
  have hd : 5^(2*k) ∣ 5^(2*k+1) := by
    rw [Nat.pow_succ]
    exact Nat.dvd_mul_right _ _
  constructor
  · apply (Nat.dvd_mod_iff hd).mp
    rw [hr, hpow]
    exact Nat.dvd_refl _
  · intro div
    have zero := Nat.mod_eq_zero_of_dvd div
    have pos : 0 < 25^k := Nat.pow_pos (by decide)
    omega

set_option exponentiation.threshold 6250 in
theorem first_two_depths (k : Nat) (pos : 0 < k) (bound : k ≤ 2) :
    ∃ n x y, FailedSelectorAt k n x y := by
  rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
  · exact ⟨4928800151,66610,22179,primitive_depth_one_obstruction⟩
  · exact ⟨SunPrimitiveFinite.target,SunPrimitiveFinite.witnessX,
      SunPrimitiveFinite.witnessY,SunPrimitiveFinite.primitive_depth_two_certificate⟩

/-- Assemble both CRT channels, the coordinate bounds and the 5-adic digit
into the stated all-exponent failure for the constructed input. -/
theorem failure_of_crt_coordinates {k M x y : Nat} {qs₀ qs₁ : List Nat}
    (he : 2 ≤ selectorPeriod k) (hM : M < 3^(selectorPeriod k))
    (hx : 3^(selectorPeriod k) ≤ x) (hxx : x < 3^(selectorPeriod k)+M) (hy : y<M)
    (h8 : (9+x^2+y^2)%8=6) (h9 : (9+x^2+y^2)%9=1)
    (h5 : (9+x^2+y^2)%5^(2*k+1)=25^k)
    (len₀ : selectorPeriod k+3 ≤ Sun.PrimitiveSelector.chainLcm 3 qs₀)
    (len₁ : selectorPeriod k+2 ≤ Sun.PrimitiveSelector.chainLcm 3 qs₁)
    (rows₀ : ChannelRows (9+x^2+y^2) 0 3 3 qs₀)
    (rows₁ : ChannelRows (9+x^2+y^2) 1 2 3 qs₁) :
    FailedSelectorAt k (10+x^2+y^2) x y := by
  obtain ⟨lo,hi⟩ := crt_shell he hM hx hxx hy
  have top : 25^(selectorPeriod k) ≤ 9^(25*selectorPeriod k) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  refine ⟨by omega,lo,Nat.lt_of_lt_of_le hi top,?_,?_,?_⟩
  · have sub : 10+x^2+y^2-1=9+x^2+y^2 := by omega
    rw [sub, h5]
  · rfl
  · have excluded := excludes_of_channel_rows h8 h9 (Nat.lt_trans
        (show 9+x^2+y^2 < 10+x^2+y^2 by omega) hi) len₀ len₁ rows₀ rows₁
    intro c d u v rep
    have squares (p e : Nat) : (p^e)^2=(p^2)^e := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e 2]
    simp only [Nat.mul_pow,squares] at rep
    change 10+x^2+y^2 = 1+4^c*25^d+u^2+v^2 at rep
    exact excluded c d u v (by omega)

#print axioms exact_five_order
#print axioms first_two_depths
#print axioms failure_of_crt_coordinates

end PrimitiveSelector
