import Mathlib

open scoped BigOperators
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

theorem physical_domain_density_le_one {G Z : Type*} [Fintype G] [Nonempty G] [Fintype Z]
    [Nonempty Z] {m : ℕ} (A : Finset ((Fin m → G) × Z)) {d : ℝ}
    (density : d ≤ 𝔼 z : Z, 𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0) : d ≤ 1 := by
  classical
  have rowCap (z : Z) : (𝔼 w : Fin m → G, if (w,z) ∈ A then (1:ℝ) else 0) ≤ 1 := by
    simpa only [Fintype.expect_const] using Finset.expect_le_expect (s := univ)
      (fun (w : Fin m → G) _ => (by split_ifs <;> norm_num : (if (w,z) ∈ A then (1:ℝ) else 0) ≤ 1))
  exact density.trans (by
    simpa only [Fintype.expect_const] using Finset.expect_le_expect (s := univ) (fun z _ => rowCap z))

theorem genuine_original_mark_energy_range {m : ℕ} (hm : 0 < m) {d : ℝ}
    (hd : 0 < d) (d1 : d ≤ 1) :
    let μ₀ := d^(2^m)
    let α := μ₀/4
    let η := (α/(m:ℝ))^m
    let e := α^4*η^4
    0 < e ∧ e ≤ 1 := by
  intro μ₀ α η e
  have muPos : 0 < μ₀ := pow_pos hd _
  have muOne : μ₀ ≤ 1 := by simpa using pow_le_pow_left₀ hd.le d1 (2^m)
  have ap : 0 < α := div_pos muPos (by norm_num)
  have a1 : α ≤ 1 := by dsimp only [α]; linarith
  have mp : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have mp' : 0 < (m:ℝ) := zero_lt_one.trans_le mp
  have etaPos : 0 < η := pow_pos (div_pos ap mp') _
  have etaOne : η ≤ 1 := by
    have an : α/(m:ℝ) ≤ 1 := (div_le_iff₀ mp').mpr (by simpa using a1.trans mp)
    simpa using pow_le_pow_left₀ (div_nonneg ap.le mp'.le) an m
  have ep : 0 < e := mul_pos (pow_pos ap _) (pow_pos etaPos _)
  have e1 : e ≤ 1 := by
    simpa using mul_le_mul (pow_le_pow_left₀ ap.le a1 4) (pow_le_pow_left₀ etaPos.le etaOne 4)
      (pow_nonneg etaPos.le 4) (by norm_num : (0:ℝ)≤1^4)
  exact ⟨ep,e1⟩

end E138Regularity.PhysicalProbeSampling
