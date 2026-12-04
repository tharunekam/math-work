module

public import SampledPhaseNesting
public import Mathlib.Logic.Equiv.Fin.Basic

public section

open Filter Topology

namespace Erdos120Research

/-- Some one of M grid phases puts each real translation within 1/M of
an integer, on the upper side. -/
theorem finite_grid_phase (M : ℕ) (hM : 0 < M) (y : ℝ) :
    ∃ (j : Fin M) (z : ℤ),
      (z : ℝ) ≤ y + (j.val : ℝ) / M ∧ y + (j.val : ℝ) / M < (z : ℝ) + 1 / M := by
  let k : ℤ := ⌈-((M : ℝ) * y)⌉
  let q : ℤ := k / M
  let v : ℤ := k % M
  have hpos : 0 < (M : ℤ) := by exact_mod_cast hM
  have hv₀ : 0 ≤ v := Int.emod_nonneg k hpos.ne'
  have hvM : v < M := Int.emod_lt_of_pos k hpos
  let j : Fin M := ⟨v.toNat, by omega⟩
  have hj : (j.val : ℤ) = v := Int.toNat_of_nonneg hv₀
  have hdecomp : (j.val : ℤ) + (M : ℤ) * q = k := by
    rw [hj]
    exact Int.emod_add_mul_ediv _ _
  have heq : (j.val : ℝ) + (M : ℝ) * q = (k : ℝ) := by exact_mod_cast hdecomp
  have hlow : -((M : ℝ) * y) ≤ k := Int.le_ceil _
  have hhigh : (k : ℝ) < -((M : ℝ) * y) + 1 := Int.ceil_lt_add_one _
  have hpos' : 0 < (M : ℝ) := by exact_mod_cast hM
  refine ⟨j, -q, ?_, ?_⟩
  · push_cast
    field_simp [hpos'.ne']
    linarith only [heq, hlow]
  · push_cast
    rw [← sub_lt_sub_iff_right y, add_sub_cancel_left]
    field_simp [hpos'.ne']
    linarith only [heq, hhigh]

/-- For any finite family of nonzero real slopes and any positive null
sequence, finite samples suffice for every translation at those slopes to hit
a single open periodic arc. The same samples work for arbitrarily high
positive integer frequencies. Each slope uses M distinct source indices. -/
theorem finite_slopes_all_translations {a : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hzero : Tendsto a atTop (𝓝 0))
    (N : ℕ) (s : Fin N → ℝ) (hs : ∀ i, s i ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (g : Fin N × Fin M → ℕ), 0 < M ∧ Function.Injective g ∧
      ∀ T : ℝ, ∃ f : ℤ, 0 < f ∧ T < (f : ℝ) ∧ ∀ (i : Fin N) (b : ℝ),
        ∃ (j : Fin M) (z : ℤ),
          (z : ℝ) < (f : ℝ) * (b + s i * a (g (i,j))) ∧
          (f : ℝ) * (b + s i * a (g (i,j))) < (z : ℝ) + ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
  have hMpos : 0 < (M : ℝ) := (div_pos (by norm_num) hε).trans hM
  have hMnat : 0 < M := by exact_mod_cast hMpos
  have hgrid : 1 / (M : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hMpos]
    have := (div_lt_iff₀ hε).mp hM
    linarith
  let e : Fin N × Fin M ≃ Fin (N*M) := finProdFinEquiv
  let slopes (t : Fin (N*M)) := s (e.symm t).1
  let phases (t : Fin (N*M)) : ℝ := ((e.symm t).2.val : ℝ) / M + ε / 4
  obtain ⟨g, hg, hinter⟩ :=
    finite_signed_phase_interpolation ha hzero (N*M) slopes phases (fun _ => ε/4)
      (fun t => hs (e.symm t).1) (fun _ => by linarith)
  refine ⟨M, g ∘ e, hMnat, hg.injective.comp e.injective, ?_⟩
  intro T
  obtain ⟨f, hf, hT, hall⟩ := hinter T
  refine ⟨f, hf, hT, ?_⟩
  intro i b
  obtain ⟨j, z, hz₁, hz₂⟩ := finite_grid_phase M hMnat ((f : ℝ) * b)
  obtain ⟨w, hw₁, hw₂⟩ := hall (e (i,j))
  simp only [slopes, phases, Equiv.symm_apply_apply] at hw₁ hw₂
  refine ⟨j, z+w, ?_, ?_⟩ <;>
    simp only [Int.cast_add, Function.comp_apply, mul_add] <;> linarith

end Erdos120Research

#print axioms Erdos120Research.finite_grid_phase
#print axioms Erdos120Research.finite_slopes_all_translations
