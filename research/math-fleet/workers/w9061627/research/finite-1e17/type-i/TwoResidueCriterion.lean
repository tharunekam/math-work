import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exhaustive two-residue search used to produce positive Type-I witnesses
for the finite 5/n computation. The result is independent of a finite bound
or of a primality hypothesis on the denominator. -/

namespace FiveTrial.TypeISearch

private theorem complementary_residue {m x y r s : ℕ} (xr : x ≡ r [MOD m])
    (pair : x*y ≡ 1 [MOD m]) (inv : r*s ≡ 1 [MOD m]) : y ≡ s [MOD m] := calc
  y ≡ (r*s)*y [MOD m] := by simpa only [one_mul] using inv.symm.mul_right y
  _ = s*(r*y) := by ring
  _ ≡ s*(x*y) [MOD m] := (xr.symm.mul_right y).mul_left s
  _ ≡ s [MOD m] := by simpa only [mul_one] using pair.mul_left s

/-- For any positive N<m² congruent to one, one of the two factors must be
the least positive representative of its residue. The two divisibility tests
are both necessary and sufficient for existence of a witness with N=f*e. -/
theorem factors_iff_two_residues {m N p r s : ℕ} (positive : 0<N)
    (small : N<m*m) (one : N ≡ 1 [MOD m]) (rp : 0<r) (sp : 0<s)
    (rsmall : r<m) (ssmall : s<m) (negative : m∣p+r) (inv : r*s ≡ 1 [MOD m]) :
    (∃ f e : ℕ, 0<f ∧ 0<e ∧ f*e=N ∧ m∣p+f) ↔ r∣N ∨ s∣N := by
  constructor
  · rintro ⟨f,e,_,_,factor,good⟩
    have fr : f ≡ r [MOD m] := Nat.ModEq.add_left_cancel' p
      (good.modEq_zero_nat.trans negative.modEq_zero_nat.symm)
    have pair : f*e ≡ 1 [MOD m] := factor.symm ▸ one
    have es := complementary_residue fr pair inv
    by_cases first : f<m
    · have eq := fr.eq_of_lt_of_lt first rsmall
      exact Or.inl ⟨e,by simpa only [← eq] using factor.symm⟩
    · have second : e<m := by
        by_contra! le
        have := Nat.mul_le_mul (show m≤f by omega) le
        omega
      have eq := es.eq_of_lt_of_lt second ssmall
      exact Or.inr ⟨f,by rw [← eq, Nat.mul_comm e f]; exact factor.symm⟩
  · rintro (⟨e,h⟩|⟨f,h⟩)
    · have ep : 0<e := by
        by_contra! le
        have zero : e=0 := by omega
        simp [zero] at h
        omega
      exact ⟨r,e,rp,ep,h.symm,negative⟩
    · have fp : 0<f := by
        by_contra! le
        have zero : f=0 := by omega
        simp [zero] at h
        omega
      have pair : s*f ≡ 1 [MOD m] := h ▸ one
      have inverse : s*r ≡ 1 [MOD m] := by simpa only [Nat.mul_comm s r] using inv
      have fr : f ≡ r [MOD m] := complementary_residue (Nat.ModEq.refl s) pair inverse
      have good : m∣p+f := Nat.modEq_zero_iff_dvd.mp ((fr.add_left p).trans negative.modEq_zero_nat)
      refine ⟨f,s,fp,sp,?_,good⟩
      rw [Nat.mul_comm f s]
      exact h.symm

/-- The fixed-product search criterion at the actual Type-I constants. -/
theorem positive_type_i_iff {a d p r s : ℕ} (ap : 0<a) (dp : 0<d)
    (rp : 0<r) (sp : 0<s) (rsmall : r<5*a*d) (ssmall : s<5*a*d)
    (negative : 5*a*d∣p+r) (inv : r*s ≡ 1 [MOD 5*a*d]) :
    (∃ f e : ℕ, 0<f ∧ 0<e ∧ f*e=a*(5*a*d)+1 ∧ 5*a*d∣p+f) ↔
      r∣a*(5*a*d)+1 ∨ s∣a*(5*a*d)+1 := by
  let m := 5*a*d
  have am : a≤a*d := by simpa using Nat.mul_le_mul_left a dp
  have ide : m=5*(a*d) := by dsimp [m]; ring
  have mp : 0<m := by omega
  have sep : a+1<m := by omega
  have tiny : a*m+1<m*m := calc
    _ ≤ (a+1)*m := by nlinarith only [mp]
    _ < m*m := Nat.mul_lt_mul_of_pos_right sep mp
  have one : a*m+1 ≡ 1 [MOD m] := by
    simpa only [Nat.mul_comm m a] using (Nat.ModEq.modulus_mul_add (m:=m) (a:=a) (b:=1))
  exact factors_iff_two_residues (Nat.zero_lt_succ _) tiny one rp sp rsmall ssmall negative inv

end FiveTrial.TypeISearch

#print axioms FiveTrial.TypeISearch.factors_iff_two_residues
#print axioms FiveTrial.TypeISearch.positive_type_i_iff
