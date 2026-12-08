import ManyLargeActualIncompleteWeylShifts
import ScalarPowerRecurrence

namespace E138Regularity.Higher
open Finset OMA.PowerRecurrence
open scoped BigOperators

noncomputable def originalQuadraticWeyl (a b c : ℝ) (j : ℕ) : ℂ :=
  recurPhase (a*(j:ℝ)^2+b*(j:ℝ)+c)

theorem actual_original_phase_chord (x y : ℝ) :
    recurPhase x*starRingEnd ℂ (recurPhase y)=recurPhase (x-y) := by
  have cj : starRingEnd ℂ (recurPhase y)=recurPhase (-y) := by
    rw [recurPhase,recurPhase,←Complex.exp_conj]
    congr 1
    rw [map_mul,Complex.conj_ofReal,Complex.conj_I]
    push_cast
    ring
  rw [cj,←recurPhase_add,sub_eq_add_neg]

/-- The unit factor from a genuine quadratic overlap is independent of
its running index. The original linear and constant terms are arbitrary. -/
theorem norm_actual_quadratic_weyl_overlap (a b c : ℝ) (N h : ℕ) :
    ‖originalWeylOverlap (originalQuadraticWeyl a b c) N h‖=
      ‖∑ j ∈ range (N-h), recurPhase ((j:ℝ)*(2*(h:ℝ)*a))‖ := by
  let offset := a*(h:ℝ)^2+b*(h:ℝ)
  have eq : originalWeylOverlap (originalQuadraticWeyl a b c) N h=
      recurPhase offset*(∑ j ∈ range (N-h), recurPhase ((j:ℝ)*(2*(h:ℝ)*a))) := by
    unfold originalWeylOverlap
    rw [mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    unfold originalQuadraticWeyl
    rw [actual_original_phase_chord,←recurPhase_add,Nat.cast_add]
    congr 1
    dsimp only [offset]
    ring
  rw [eq,norm_mul,norm_recurPhase,one_mul]

/-- Extract the actual linear near-integer relations from the full
positive density of large quadratic derivative shifts. -/
theorem quadratic_weyl_original_hits (a b c δ : ℝ) (N : ℕ)
    (dp : 0<δ) (size : 8≤δ^2*(N:ℝ))
    (signal : δ*(N:ℝ)≤‖∑ j ∈ range N, originalQuadraticWeyl a b c j‖) :
    ∃ S : Finset ℕ, δ^2*(N:ℝ)/4≤S.card ∧ ∀ h ∈ S, h<N ∧
      ∃ z : ℤ, |(h:ℝ)*(2*a)-(z:ℝ)|≤4/(δ^2*(N:ℝ)) := by
  have unit (j) : ‖originalQuadraticWeyl a b c j‖≤1 := (norm_recurPhase _).le
  obtain ⟨S,mass,shifts⟩ := many_large_actual_incomplete_weyl_shifts
    (originalQuadraticWeyl a b c) N δ unit dp size signal
  refine ⟨S,mass,?_⟩
  intro h hh
  obtain ⟨_,cap,large,_⟩ := shifts h hh
  let w := (h:ℝ)*(2*a)
  let e := |w-(round w:ℝ)|
  have e0 : 0≤e := abs_nonneg _
  refine ⟨cap,round w,?_⟩
  change e≤_
  have pos : 0<δ^2*(N:ℝ) := by linarith only [size]
  by_cases zero : e=0
  · rw [zero]
    positivity
  · have ep : 0<e := lt_of_le_of_ne e0 (Ne.symm zero)
    have width := geom_phase_le (t:=w) ep (le_refl e) (N-h)
    rw [norm_actual_quadratic_weyl_overlap] at large
    have bound : δ^2*(N:ℝ)/8≤(2*e)⁻¹ := large.trans (by
      simpa only [w,mul_comm,mul_left_comm,mul_assoc] using width)
    rw [inv_eq_one_div] at bound
    have h' := (le_div_iff₀ (by positivity : 0<2*e)).mp bound
    apply (le_div_iff₀ pos).mpr
    nlinarith only [h']

end E138Regularity.Higher
