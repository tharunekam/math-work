import Mathlib

namespace WilsonOneSided

/-- Every nonzero residue modulo a prime exceeding K lies on one side of
a rational with denominator q ≤ K. Its signed error has an explicit upper
and lower bound. The latter is what allows divergent reciprocal weights
to force a forward subset sum. -/
theorem prime_fraction_approximation {K p a : ℕ} (Kpos : 0 < K) (hp : p.Prime)
    (beyond : K < p) (apos : 0 < a) (proper : a < p) :
    ∃ q : ℕ, 0 < q ∧ q ≤ K ∧ ∃ b : ℤ, 0 ≤ b ∧ b ≤ q ∧
      1/(p:ℝ) ≤ (q:ℝ)*|(a:ℝ)/p-(b:ℝ)/q| ∧
      |(a:ℝ)/p-(b:ℝ)/q| ≤ (1/(K:ℝ))/(q:ℝ) := by
  let x : ℝ := (a:ℝ)/p
  have pR : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have KR : 0 < (K:ℝ) := by exact_mod_cast Kpos
  have x0 : 0 < x := by dsimp [x]; positivity
  have x1 : x < 1 := by
    dsimp [x]
    exact (div_lt_one pR).mpr (by exact_mod_cast proper)
  obtain ⟨q,qpos,qle,closest⟩ := Real.exists_nat_abs_mul_sub_round_le x Kpos
  let b : ℤ := round ((q:ℝ)*x)
  have qR : 0 < (q:ℝ) := by exact_mod_cast qpos
  change |(q:ℝ)*x-(b:ℝ)| ≤ 1/((K:ℝ)+1) at closest
  have short : |(q:ℝ)*x-(b:ℝ)|<1 := closest.trans_lt
    ((div_lt_one (by positivity)).mpr (by linarith))
  obtain ⟨sm,lg⟩ := abs_lt.mp short
  have qx0 := mul_pos qR x0
  have qx1 := mul_lt_mul_of_pos_left x1 qR
  rw [mul_one] at qx1
  have b0 : 0 ≤ b := by
    by_contra! neg
    have t : (b:ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
    linarith
  have bq : b ≤ q := by
    by_contra! more
    have t : (q:ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (show (q:ℤ)+1 ≤ b by omega)
    linarith
  have different : (q:ℤ)*a-b*p ≠ 0 := by
    intro eq
    have divides : (p:ℤ) ∣ ((q*a:ℕ):ℤ) := by
      refine ⟨b,?_⟩
      push_cast
      linarith
    rcases hp.dvd_mul.mp (Int.ofNat_dvd.mp divides) with d | d
    · have := Nat.le_of_dvd qpos d
      omega
    · have := Nat.le_of_dvd apos d
      omega
  have positive := abs_pos.mpr different
  have absolute : (1:ℝ) ≤ |(q:ℝ)*a-(b:ℝ)*p| := by
    exact_mod_cast (show (1:ℤ) ≤ |(q:ℤ)*a-b*p| by omega)
  have expand : (p:ℝ)*((q:ℝ)*x-b)=(q:ℝ)*a-(b:ℝ)*p := by
    dsimp [x]
    field_simp
    <;> ring
  have normalized : (q:ℝ)*(x-(b:ℝ)/q)=(q:ℝ)*x-b := by
    field_simp
    <;> ring
  have mag : |(q:ℝ)*x-b|=(q:ℝ)*|x-(b:ℝ)/q| := by
    rw [←normalized,abs_mul,abs_of_pos qR]
  refine ⟨q,qpos,qle,b,b0,bq,?_,?_⟩
  · change 1/(p:ℝ) ≤ (q:ℝ)*|x-(b:ℝ)/q|
    apply (div_le_iff₀ pR).mpr
    rw [←expand,abs_mul,abs_of_pos pR,mag] at absolute
    nlinarith
  · change |x-(b:ℝ)/q| ≤ (1/(K:ℝ))/(q:ℝ)
    apply (le_div_iff₀ qR).mpr
    rw [mul_comm,←mag]
    exact closest.trans (one_div_le_one_div_of_le KR (by linarith))

#print axioms prime_fraction_approximation
end WilsonOneSided
