import RamseyPaleyCirculant
import RamseyPaleyDensity

namespace Erdos77PaleySharp

open Erdos77PaleyBase Erdos77PaleyCompression Erdos77PaleyRadical

/-- The exact Lovász upper estimate for every length and every ordinary code on
all twelve fixed outsiders. Only the original ten actual old-edge witnesses
are used to test separation. -/
theorem actual_upper (n s : ℕ) (W : ℕ → ℕ → ℕ)
    (valid : ∀ i, i<n → ∀ j, j<s → W i j∈outside)
    (separate : ∀ i, i<n → ∀ k, k<n → i≠k → ∃ j, j<s ∧ hit (W i j) (W k j)=false) :
    (n:ℝ) ≤ (2+Real.sqrt 5)^s := by
  apply sharp_of_integer_bounds
  intro p q hq
  let A : ℤ := p^2-2*p*q
  let B : ℤ := 2*p*q
  let C : ℤ := -2*q^2
  have hc : C≠0 := by dsimp [C]; positivity
  have hd : 0 < Erdos77PaleyCirculant.D A B C := by
    unfold Erdos77PaleyCirculant.D
    nlinarith [sq_nonneg A,sq_nonneg B,sq_pos_of_ne_zero hc]
  have orth : 2*(A*C)+2*(B*C)+B*B=0 := by dsimp [A,B,C]; ring
  have h := Erdos77PaleyCirculant.circulant_bound A B C hd orth n s W valid separate
  have hreal : (n:ℝ)*((Erdos77PaleyCirculant.M A B C:ℝ)*(Erdos77PaleyCirculant.M A B C:ℝ))^s
      ≤ (Erdos77PaleyCirculant.U A B C:ℝ)^s := by exact_mod_cast h
  have ha : (A:ℝ)=a p q := by dsimp [A,a]; push_cast <;> ring
  have hb : (B:ℝ)=b p q := by dsimp [B,b]; push_cast <;> ring
  have hc' : (C:ℝ)=c q := by dsimp [C,c]; push_cast <;> ring
  have hD : (Erdos77PaleyCirculant.D A B C:ℝ)=norm p q := by
    unfold Erdos77PaleyCirculant.D norm
    push_cast
    rw [ha,hb,hc']
    ring
  have hM : (Erdos77PaleyCirculant.M A B C:ℝ)=height p q := by
    unfold Erdos77PaleyCirculant.M height
    push_cast
    rw [ha,hb,hc']
  have hU : (Erdos77PaleyCirculant.U A B C:ℝ)=numerator p q := by
    unfold Erdos77PaleyCirculant.U numerator denominator
    push_cast
    rw [hD,hM]
    ring
  rw [hM,hU] at hreal
  simpa only [denominator,pow_two] using hreal

end Erdos77PaleySharp
#print axioms Erdos77PaleySharp.actual_upper
