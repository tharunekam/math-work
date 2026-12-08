import SharpQuadraticWeylViaOriginalHits
import AmplifyVaryingOriginalWeylDenominators

namespace E138Regularity.Higher
open Finset OMA.PowerRecurrence
open scoped BigOperators

noncomputable def originalCubicWeyl (a b c d : ℝ) (j : ℕ) : ℂ :=
  recurPhase (a*(j:ℝ)^3+b*(j:ℝ)^2+c*(j:ℝ)+d)

theorem actual_cubic_weyl_overlap (a b c d : ℝ) (N h : ℕ) :
    originalWeylOverlap (originalCubicWeyl a b c d) N h =
      ∑ j ∈ range (N-h), originalQuadraticWeyl (3*(h:ℝ)*a) (3*a*(h:ℝ)^2+2*b*h)
        (a*(h:ℝ)^3+b*(h:ℝ)^2+c*h) j := by
  unfold originalWeylOverlap
  apply sum_congr rfl
  intro j _
  unfold originalCubicWeyl originalQuadraticWeyl
  rw [actual_original_phase_chord,Nat.cast_add]
  congr 1
  ring

/-- Every genuinely large cubic derivative yields its own short
denominator. The full original set of such shifts has density δ²/4;
the rational errors are measured at the fixed full-interval scale. -/
theorem cubic_weyl_original_denominators (a b c d δ η ε : ℝ) (N Q : ℕ)
    (dp : 0<δ) (ep : 0<η) (eu : η≤1) (eps : 0≤ε) (relative : η=δ^2/8)
    (size : 8≤δ^2*(N:ℝ)) (large : (2:ℝ)^19≤η^6*(η*N))
    (qRoom : 80≤(Q:ℝ)*η^2) (errorRoom : (2:ℝ)^23≤ε*(η^8*(η*N)^2))
    (signal : δ*(N:ℝ)≤‖∑ j ∈ range N, originalCubicWeyl a b c d j‖) :
    ∃ (S : Finset ℕ) (m : ℕ → ℕ), δ^2*(N:ℝ)/4≤S.card ∧ ∀ h ∈ S, h<N ∧
      0<m h ∧ m h≤Q ∧ ∃ z : ℤ, |(m h:ℝ)*(h:ℝ)*(3*a)-(z:ℝ)|≤ε := by
  classical
  have unit (j) : ‖originalCubicWeyl a b c d j‖≤1 := (norm_recurPhase _).le
  obtain ⟨S,mass,shifts⟩ := many_large_actual_incomplete_weyl_shifts
    (originalCubicWeyl a b c d) N δ unit dp size signal
  have point (h) (hh : h ∈ S) : ∃ m : ℕ, 0<m ∧ m≤Q ∧
      ∃ z : ℤ, |(m:ℝ)*(h:ℝ)*(3*a)-(z:ℝ)|≤ε := by
    obtain ⟨_,cap,raw,length⟩ := shifts h hh
    let M := N-h
    have top : (M:ℝ)≤N := by exact_mod_cast Nat.sub_le N h
    have below : η*(N:ℝ)≤M := by rw [relative]; linarith only [length]
    have mp : 0<(M:ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt cap)
    have mlarge : (2:ℝ)^19≤η^6*(M:ℝ) :=
      large.trans (mul_le_mul_of_nonneg_left below (by positivity))
    rw [actual_cubic_weyl_overlap] at raw
    have heavy : η*(M:ℝ)≤‖∑ j ∈ range (N-h), originalQuadraticWeyl (3*(h:ℝ)*a)
        (3*a*(h:ℝ)^2+2*b*h) (a*(h:ℝ)^3+b*(h:ℝ)^2+c*h) j‖ := calc
      _ ≤ η*(N:ℝ) := mul_le_mul_of_nonneg_left top ep.le
      _ ≤ _ := by rw [relative]; linarith only [raw]
    obtain ⟨m,z,mpos,small,accurate⟩ := sharp_quadratic_weyl_via_original_hits
      (3*(h:ℝ)*a) (3*a*(h:ℝ)^2+2*b*h) (a*(h:ℝ)^3+b*(h:ℝ)^2+c*h) η M ep eu mlarge heavy
    have mcap : m≤Q := by
      by_contra! wrong
      have reverse := mul_lt_mul_of_pos_right (show (Q:ℝ)<m by exact_mod_cast wrong) (sq_pos_of_pos ep)
      linarith only [reverse,small,qRoom]
    have scale := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ep.le (Nat.cast_nonneg N)) below 2) (by positivity : 0≤η^8)
    have upper := errorRoom.trans (mul_le_mul_of_nonneg_left scale eps)
    have no : |(m:ℝ)*(3*(h:ℝ)*a)-(z:ℝ)|≤ε := by
      by_contra! bad
      have contradiction := mul_lt_mul_of_pos_left bad (by positivity : 0<η^8*(M:ℝ)^2)
      nlinarith only [accurate,upper,contradiction]
    refine ⟨m,mpos,mcap,z,?_⟩
    convert no using 2 <;> ring
  let m (h : ℕ) := if hh : h ∈ S then (point h hh).choose else 1
  refine ⟨S,m,mass,?_⟩
  intro h hh
  refine ⟨(shifts h hh).2.1,?_⟩
  simpa only [m,dif_pos hh] using (point h hh).choose_spec

end E138Regularity.Higher
