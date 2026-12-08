import lemmas.PrimitiveBinaryNorm
import lemmas.PrimitiveFinite

/-!
Count the second exponents on which the 3-adic valuation alone bounds the
first exponent. This test concerns a single input n. The two possible binary
factors of the second root are 1 and 2 on the 7 modulo 8 stratum.
-/
namespace SunJointValuation

private def odd_through_three (n s : Nat) : Bool :=
  decide (n % 9 ≠ s % 9 ∨ (n % 27 = s % 27 ∧ n % 81 ≠ s % 81))

def filterExponent (n d : Nat) : Bool :=
  let s := (25^(d%27))%81
  odd_through_three (n%81) s && odd_through_three (n%81) (4*s)

/-- Every admissible input row has precisely thirteen marked classes of d. -/
theorem thirteen_classes (n : Nat) (hn : n%3=1) :
    ((List.range 27).filter (filterExponent n)).length = 13 := by
  have table : ∀ r : Fin 81, r.val % 3 = 1 →
      ((List.range 27).filter (filterExponent r.val)).length = 13 := by decide +kernel
  have h := table ⟨n%81, Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd n (by decide : 3 ∣ 81)] using hn)
  have same : filterExponent (n%81) = filterExponent n := by
    funext d
    simp only [filterExponent, Nat.mod_mod]
  simpa only [same] using h

private theorem pow_period (d : Nat) : 25^d % 81 = 25^(d%27) % 81 := by
  conv =>
    lhs
    rw [← Nat.mod_add_div d 27, Nat.pow_add, Nat.pow_mul, Nat.mul_mod,
        Nat.pow_mod (25^27), show 25^27 % 81 = 1 by decide, Nat.one_pow]
  simp

private theorem cut (n s r x y : Nat) (hn : n%3=1) (hs : s%3=1)
    (hr : 81 ∣ r) (h : n=r+s+(x^2+y^2)) (good : odd_through_three n s = true) : False := by
  have unit3 (u v : Nat) (huv : 3 ∣ u^2+v^2) : 3 ∣ u ∧ 3 ∣ v :=
    SunPrimitiveFinite.dvd_coords (p:=3) (mask:=3) (by decide)
      (Nat.mod_eq_zero_of_dvd huv)
  have z3 : 3 ∣ x^2+y^2 := by omega
  have z9 := PrimitiveSelector.binaryNormEvenStep (q:=3) (by decide) unit3 0 x y z3
  have z9' : 9 ∣ x^2+y^2 := z9
  have z81 (h27 : 27 ∣ x^2+y^2) : 81 ∣ x^2+y^2 :=
    PrimitiveSelector.binaryNormEvenStep (q:=3) (by decide) unit3 1 x y h27
  have g := of_decide_eq_true good
  rcases g with g | ⟨g27,g81⟩
  · omega
  · have zz := z81 (by omega)
    omega

/-- On all thirteen marked exponent classes, either permitted binary factor
of the second root forces the exponent of 3 in the first root to be at most 1. -/
theorem first_exponent_le_one {n a b c d x y : Nat} (hn : n%3=1)
    (hc : c=0 ∨ c=1) (hd : filterExponent n d = true)
    (eqn : n=(2^a*3^b)^2+(2^c*5^d)^2+x^2+y^2) : b ≤ 1 := by
  apply Classical.byContradiction
  intro hsmall
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ b)
  have hr : 81 ∣ (2^a*3^b)^2 := by
    subst b
    exact ⟨(2^a*3^j)^2, by
      simp only [Nat.pow_add, Nat.mul_pow, show (3^2)^2 = (81 : Nat) by decide]
      ac_rfl⟩
  have sq (p k : Nat) : (p^k)^2=(p^2)^k := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm k 2]
  have same : n=(2^a*3^b)^2+4^c*25^d+(x^2+y^2) := by
    simpa only [Nat.add_assoc, Nat.mul_pow, sq] using eqn
  have p81 := pow_period d
  have p3 : 25^d % 3 = 1 := by rw [Nat.pow_mod]; simp
  have ⟨g1,g4⟩ := Bool.and_eq_true_iff.mp hd
  rcases hc with rfl|rfl
  · simp only [Nat.pow_zero, Nat.one_mul] at same
    apply cut n (25^d) _ x y hn p3 hr same
    simpa only [odd_through_three, ← p81, Nat.mod_mod_of_dvd _ (by decide : 9∣81),
      Nat.mod_mod_of_dvd _ (by decide : 27∣81), Nat.mod_mod] using g1
  · simp only [Nat.pow_one] at same
    apply cut n (4*25^d) _ x y hn (by rw [Nat.mul_mod, p3]) hr same
    have off : 4*(25^d%81)%81 = 4*25^d%81 := Nat.mul_mod_mod ..
    have reduce (m : Nat) (hm : m ∣ 81) : 4*(25^(d%27)%81)%m = 4*25^d%m := by
      rw [← p81, ← Nat.mod_mod_of_dvd (4*(25^d%81)) hm, off, Nat.mod_mod_of_dvd _ hm]
    simpa only [odd_through_three, reduce 9 (by decide), reduce 27 (by decide),
      reduce 81 (by decide), Nat.mod_mod_of_dvd _ (by decide : 9∣81),
      Nat.mod_mod_of_dvd _ (by decide : 27∣81), Nat.mod_mod] using g4

end SunJointValuation

#print axioms SunJointValuation.thirteen_classes
#print axioms SunJointValuation.first_exponent_le_one
