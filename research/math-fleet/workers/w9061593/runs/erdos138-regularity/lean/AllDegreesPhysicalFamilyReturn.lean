import GeneralPowerRecurrenceBound

namespace E138Regularity.Higher

/-- A coefficient-independent finite-rank exponent. It is deliberately coarse;
its finiteness suffices for power-width physical charts in a fixed dimension. -/
def physicalFamilyReturnExponent (s C : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => (C*s+1)*physicalFamilyReturnExponent s C m+C

/-- Convert a scalar monomial-return estimate into a simultaneous return for an
arbitrary finite number of coefficients at that degree. -/
theorem simultaneous_physical_return_of_scalar {s C : ℕ}
    (scalar : ∀ (a : ℝ) (Q : ℕ), 1≤Q → ∃ (r : ℕ) (z : ℤ), 1≤r ∧ r≤Q^C ∧
      |a*(r:ℝ)^s-(z:ℝ)|≤(Q:ℝ)⁻¹)
    (m : ℕ) (a : Fin m → ℝ) (Q : ℕ) (hQ : 1≤Q) :
    ∃ (r : ℕ) (z : Fin m → ℤ), 1≤r ∧ r≤Q^(physicalFamilyReturnExponent s C m) ∧
      ∀ i, |a i*(r:ℝ)^s-(z i:ℝ)|≤(Q:ℝ)⁻¹ := by
  induction m generalizing Q with
  | zero =>
    exact ⟨1,fun i => Fin.elim0 i,by decide,by simp [physicalFamilyReturnExponent],fun i => Fin.elim0 i⟩
  | succ m ih =>
    have Qp : (0:ℝ)<Q := by exact_mod_cast (show 0<Q by omega)
    let H := Q^(C*s+1)
    have H1 : 1≤H := Nat.one_le_pow _ _ hQ
    obtain ⟨b,previous,b1,bMax,oldHit⟩ := ih (Fin.tail a) H H1
    obtain ⟨c,current,c1,cMax,newHit⟩ := scalar (a 0*(b:ℝ)^s) Q hQ
    let z : Fin (m+1) → ℤ := Fin.cons current (fun i => previous i*(c:ℤ)^s)
    refine ⟨b*c,z,Nat.mul_pos b1 c1,?_,?_⟩
    · calc
        _ ≤ H^(physicalFamilyReturnExponent s C m)*Q^C := Nat.mul_le_mul bMax cMax
        _ = _ := by rw [physicalFamilyReturnExponent,Nat.pow_add,Nat.pow_mul]
    · intro i
      cases i using Fin.cases with
      | zero =>
        simpa only [z,Fin.cons_zero,Nat.cast_mul,mul_pow,mul_assoc] using newHit
      | succ j =>
        have old := oldHit j
        have cBound : (c:ℝ)≤(Q:ℝ)^C := by exact_mod_cast cMax
        have power : (c:ℝ)^s≤(Q:ℝ)^(C*s) := by
          calc
            _ ≤ ((Q:ℝ)^C)^s := pow_le_pow_left₀ (by positivity) cBound s
            _ = _ := (pow_mul (Q:ℝ) C s).symm
        have hEq : (H:ℝ)=(Q:ℝ)^(C*s)*(Q:ℝ) := by
          change ((Q^(C*s+1):ℕ):ℝ)=_
          rw [Nat.cast_pow,pow_succ]
        have budget : (Q:ℝ)^(C*s)*(H:ℝ)⁻¹=(Q:ℝ)⁻¹ := by
          rw [hEq,mul_inv_rev]
          calc
            _ = ((Q:ℝ)^(C*s)*((Q:ℝ)^(C*s))⁻¹)*(Q:ℝ)⁻¹ := by ring
            _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ Qp.ne'),one_mul]
        calc
          |a j.succ*((b*c:ℕ):ℝ)^s-(z j.succ:ℝ)| =
              |(a j.succ*(b:ℝ)^s-(previous j:ℝ))*(c:ℝ)^s| := by
            congr 1
            simp only [z,Fin.cons_succ,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_mul,mul_pow]
            ring
          _ = (c:ℝ)^s*|a j.succ*(b:ℝ)^s-(previous j:ℝ)| := by
            rw [abs_mul,abs_of_nonneg (by positivity : 0≤(c:ℝ)^s)]
            ring
          _ ≤ (Q:ℝ)^(C*s)*(H:ℝ)⁻¹ := mul_le_mul power old (abs_nonneg _) (by positivity)
          _ = _ := budget

/-- No external simultaneous recurrence theorem is required for the qualitative
positive power exponent, at any fixed rank and any positive degree. -/
theorem all_degrees_simultaneous_physical_monomial_return (j m : ℕ) :
    ∃ B : ℕ, ∀ (a : Fin m → ℝ) (Q : ℕ), 1≤Q → ∃ (r : ℕ) (z : Fin m → ℤ),
      1≤r ∧ r≤Q^B ∧ ∀ i, |a i*(r:ℝ)^(j+1)-(z i:ℝ)|≤(Q:ℝ)⁻¹ := by
  obtain ⟨C,scalar⟩ := all_degree_polynomial_recurrence j
  exact ⟨physicalFamilyReturnExponent (j+1) C m,simultaneous_physical_return_of_scalar scalar m⟩

end E138Regularity.Higher
