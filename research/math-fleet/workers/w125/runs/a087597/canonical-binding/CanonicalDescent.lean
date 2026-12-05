import OMAStatements.S_oeis_a087597
import ConstantUpper

namespace A087597.W125

open OMA.S_oeis_a087597

/-- Bind the squareclass descent to the exact `a040115` from the accepted
statement. The digit append computation is the W53 CanonicalDigitRun lemma. -/
theorem canonical_constant_upper_descent (h : ℕ)
    (roots : SquarePair (9*h + h%10) (a040115 h)) : a040115 h = 0 := by
  apply constant_upper_descent h a040115 _ _ roots
  · intro n hn
    interval_cases n <;> decide
  · intro n hn
    let x := n/10
    let a := n%10
    have hx : 0 < x := by dsimp [x]; omega
    have ha : a < 10 := Nat.mod_lt _ (by decide)
    have digit : a040115 (a+10*x) = Int.natAbs ((a:ℤ) - ↑(x%10)) + 10*a040115 x := by
      unfold a040115
      rw [Nat.digits_add 10 (by decide) a x ha (Or.inr (by omega))]
      rw [Nat.digits_of_two_le_of_pos (n := x) (by decide : 2 ≤ 10) hx]
      rfl
    have hn' : a+10*x=n := by dsimp [a,x]; omega
    rw [hn'] at digit
    rw [digit]
    change Int.natAbs ((a:ℤ) - ↑(x%10)) + 10*a040115 x =
      10*a040115 x + ((x%10-a)+(a-x%10))
    omega

#print axioms canonical_constant_upper_descent

end A087597.W125

namespace A087597.W125

/-- The three interpolation samples force the leading coefficient. -/
theorem leading_from_three (A B C i d q : ℕ) (hq : 0 < q)
    (e0 : 2*C = i*(i+1)) (e1 : 2*(A+B+C) = (i+d)*(i+d+1))
    (e2 : 2*(A*(q+1)^2+B*(q+1)+C) = (i+d*(q+1))*(i+d*(q+1)+1)) : 2*A=d^2 := by
  have z0 : 2*(C:ℤ) = (i:ℤ)*(i+1) := by exact_mod_cast e0
  have z1 : 2*((A:ℤ)+B+C) = ((i:ℤ)+d)*(i+d+1) := by exact_mod_cast e1
  have z2 : 2*((A:ℤ)*((q:ℤ)+1)^2+B*(q+1)+C) = ((i:ℤ)+d*(q+1))*(i+d*(q+1)+1) := by
    exact_mod_cast e2
  have eq : (2*(A:ℤ)-(d:ℤ)^2)*((q:ℤ)*(q+1)) = 0 := by
    linear_combination z2 - ((q:ℤ)+1)*z1 + (q:ℤ)*z0
  have q0 : 0 < (q:ℤ) := by exact_mod_cast hq
  have : 2*(A:ℤ)=(d:ℤ)^2 := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (by positivity))
  exact_mod_cast this

private theorem two_times_square (X : ℕ) (h : IsSquare (2*(X:ℚ))) : ∃ z, X = 2*(z*z) := by
  obtain ⟨w, hw⟩ := (Rat.isSquare_natCast_iff (n := 2*X)).mp (by simpa using h)
  have hd : 2 ∣ w*w := ⟨X,hw.symm⟩
  have hw2 : 2 ∣ w := (Nat.prime_two.dvd_mul.mp hd).elim id id
  obtain ⟨z, rfl⟩ := hw2
  exact ⟨z, by nlinarith only [hw]⟩

/-- The numerical identities given by the two H1 coefficient constructors
rule out a constant upper block irrespective of the scale of the lower digits. -/
theorem no_constant_upper_coefficients (H t d di dj : ℕ) (hd : 0 < d) (hj : 0 < dj)
    (hi : 9*di^2 = 2*10^t*d^2*(9*H+H%10))
    (ho : dj^2 = 2*10^t*d^2*OMA.S_oeis_a087597.a040115 H) : False := by
  let X := 9*H+H%10
  let Y := OMA.S_oeis_a087597.a040115 H
  have hdQ : (d:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have xi : 9*(di:ℚ)^2 = 2*10^t*(d:ℚ)^2*(X:ℚ) := by exact_mod_cast hi
  have yi : (dj:ℚ)^2 = 2*10^t*(d:ℚ)^2*(Y:ℚ) := by exact_mod_cast ho
  have xs : IsSquare (2*((10^t*X:ℕ):ℚ)) := by
    refine ⟨3*di/d, ?_⟩
    push_cast
    field_simp
    nlinarith only [xi]
  have ys : IsSquare (2*((10^t*Y:ℕ):ℚ)) := by
    refine ⟨dj/d, ?_⟩
    push_cast
    field_simp
    nlinarith only [yi]
  obtain ⟨r,hr⟩ := two_times_square (10^t*X) xs
  obtain ⟨s,hs⟩ := two_times_square (10^t*Y) ys
  have hp : SquarePair (10^t*X) (10^t*Y) := Or.inl ⟨r,s,hr,hs⟩
  have strip : ∀ k, SquarePair (10^k*X) (10^k*Y) → SquarePair X Y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hyp
      apply ih
      apply SquarePair.stripTen
      simpa only [pow_succ', Nat.mul_assoc] using hyp
  have z := canonical_constant_upper_descent H (strip t hp)
  rw [z, Nat.mul_zero] at ho
  exact (Nat.ne_of_gt (pow_pos hj 2)) ho

end A087597.W125
