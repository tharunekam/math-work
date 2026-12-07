module
prelude
public import Init.Omega
public import Init.Data.Nat.MinMax
public import Init.Data.Nat.Mod
public import Init.Data.Nat.Lemmas
public section
namespace SunA154258.AveragedSieve

/-- Clear a rational square-root cutoff exactly before counting the shifts of a semiprime. -/
theorem semiprime_cap (a b p q h X : Nat) (apos : 0<a) :
    (p*q+h ≤ X ∧ (p*q+h)*a^2 ≤ p^2*b^2) ↔
      p*q+h ≤ min X (p^2*b^2/a^2) := by
  have pos : 0<a^2 := Nat.pow_pos apos
  constructor
  · intro z
    exact Nat.le_min.mpr ⟨z.1,(Nat.le_div_iff_mul_le pos).mpr z.2⟩
  · intro z
    have both := Nat.le_min.mp z
    exact ⟨both.1,(Nat.le_div_iff_mul_le pos).mp both.2⟩

/-- If three factors are all at least p, a surviving residual must live in the fixed
initial range. The integer relation n*a^6<b^6 includes all rounding effects. -/
theorem higher_factors_small {a b p r n : Nat} (apos : 0<a) (ppos : 0<p)
    (three : p^3≤r) (shift : r<n) (cut : n*a^2≤p^2*b^2) :
    p*a^2<b^2 ∧ n*a^6<b^6 := by
  have a2 : 0<a^2 := Nat.pow_pos apos
  have p2 : 0<p^2 := Nat.pow_pos ppos
  have neg := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt three shift) a2
  have mul : p^2*(p*a^2)<p^2*b^2 := by
    rw [← Nat.mul_assoc,← Nat.pow_succ]
    exact Nat.lt_of_lt_of_le neg cut
  have psmall := Nat.lt_of_mul_lt_mul_left mul
  have bpos : 0<b^2 := by omega
  have sq : (p*a^2)^2<(b^2)^2 := Nat.pow_lt_pow_left psmall (by decide)
  have scale := Nat.mul_le_mul_right (a^4) cut
  have finish := Nat.mul_lt_mul_of_pos_right sq bpos
  have scale' : n*a^6≤(p*a^2)^2*b^2 := by
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
      Nat.mul_comm,Nat.mul_left_comm] using scale
  have finish' : (p*a^2)^2*b^2<b^6 := by
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
      Nat.mul_comm,Nat.mul_left_comm] using finish
  exact ⟨psmall,Nat.lt_of_le_of_lt scale' finish'⟩

#print axioms semiprime_cap
#print axioms higher_factors_small
end SunA154258.AveragedSieve
