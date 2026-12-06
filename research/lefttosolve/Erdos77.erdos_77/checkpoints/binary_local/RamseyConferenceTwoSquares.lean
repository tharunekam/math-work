import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Ring

namespace Erdos77RowBalls

/-- Cancelling a positive square denominator preserves integral
representability as a sum of two natural squares. -/
theorem sum_two_squares_cancel_square {n d : ℕ} (dn : d≠0)
    (h : ∃x y : ℕ,n*d^2=x^2+y^2) : ∃a b : ℕ,n=a^2+b^2 := by
  by_cases zero : n=0
  · exact ⟨0,0,by simp [zero]⟩
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp mod4
  letI : Fact p.Prime:=⟨Nat.prime_of_mem_primeFactors hp⟩
  have nz : n*d^2≠0:=mul_ne_zero zero (pow_ne_zero _ dn)
  have factor : p∈(n*d^2).primeFactors:=
    Nat.primeFactors_mono (dvd_mul_right n (d^2)) nz hp
  obtain ⟨t,e⟩:=Nat.eq_sq_add_sq_iff.mp h p factor mod4
  rw [padicValNat.mul zero (pow_ne_zero _ dn),padicValNat.pow] at e
  exact ⟨t-padicValNat p d,by omega⟩

/-- A natural number represented by two rational squares is already
represented by two natural squares. All denominator cancellations use
the ordinary integral two-square theorem in Mathlib. -/
theorem integral_two_squares_of_rational {n : ℕ} {p q : ℚ} (h : p^2+q^2=(n:ℚ)) :
    ∃a b : ℕ,n=a^2+b^2 := by
  let d:=p.den*q.den
  let A:=p.num*(q.den:ℤ)
  let B:=q.num*(p.den:ℤ)
  have denom (r : ℚ) : (r.num:ℚ)=r*r.den :=
    (div_eq_iff (by exact_mod_cast r.den_nz)).mp r.num_div_den
  have a : (A:ℚ)=p*d := by
    dsimp only [A,d]
    push_cast
    rw [denom p]
    ring
  have b : (B:ℚ)=q*d := by
    dsimp only [B,d]
    push_cast
    rw [denom q]
    ring
  have rq : (n:ℚ)*(d:ℚ)^2=(A:ℚ)^2+(B:ℚ)^2 := by rw [a,b,←h];ring
  have iz : (n:ℤ)*(d:ℤ)^2=A^2+B^2:=by exact_mod_cast rq
  have converted : ((n*d^2:ℕ):ℤ)=((A.natAbs^2+B.natAbs^2:ℕ):ℤ) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Int.natCast_natAbs,sq_abs] using iz
  apply sum_two_squares_cancel_square (d:=d) (Nat.mul_ne_zero p.den_nz q.den_nz)
  exact ⟨A.natAbs,B.natAbs,by exact_mod_cast converted⟩

/-- A prime equal to three modulo four appearing exactly once excludes two
squares over the rationals. -/
theorem no_rational_two_squares_of_single_factor {p m : ℕ} (prime : p.Prime)
    (mod4 : p%4=3) (once : ¬p∣m) : ¬∃a b : ℚ,a^2+b^2=((p*m:ℕ):ℚ) := by
  rintro ⟨a,b,h⟩
  letI : Fact p.Prime:=⟨prime⟩
  have mn : m≠0:=by rintro rfl;exact once (dvd_zero p)
  have nz:=Nat.mul_ne_zero prime.ne_zero mn
  have factor:=prime.mem_primeFactors (dvd_mul_right p m) nz
  obtain ⟨t,e⟩:=Nat.eq_sq_add_sq_iff.mp (integral_two_squares_of_rational h) p factor mod4
  rw [padicValNat.mul prime.ne_zero mn,padicValNat.self prime.one_lt,
    padicValNat.eq_zero_of_not_dvd once] at e
  omega

theorem excludes_conference_orders :
    (¬∃a b : ℚ,a^2+b^2=57) ∧ (¬∃a b : ℚ,a^2+b^2=2361) ∧ (¬∃a b : ℚ,a^2+b^2=30797) := by
  exact ⟨no_rational_two_squares_of_single_factor (p:=3) (m:=19) (by decide) (by decide) (by decide),
    no_rational_two_squares_of_single_factor (p:=3) (m:=787) (by decide) (by decide) (by decide),
    no_rational_two_squares_of_single_factor (p:=23) (m:=1339) (by decide) (by decide) (by decide)⟩

end Erdos77RowBalls

#print axioms Erdos77RowBalls.sum_two_squares_cancel_square
#print axioms Erdos77RowBalls.integral_two_squares_of_rational
#print axioms Erdos77RowBalls.no_rational_two_squares_of_single_factor
#print axioms Erdos77RowBalls.excludes_conference_orders
