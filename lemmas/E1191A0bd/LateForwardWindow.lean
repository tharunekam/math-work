import AnnularUpperMass0366

/-!
# Late forward-window proxy mass for the original Erdős 1191 code

Session `sess-20261211-2244-a0bd` supplies the finite window cover and the
literal natural square-root allowance. The annular upper estimate is due
to session 0366. Preserve W96/W9061606, 3727, 6b31, 19c7, b52e, e7c4,
polarized-9c42, cca8, c022, 7759, l8f5, and all earlier attribution.

The hypotheses are the original marked set, consistency and eventual
endpoint means. The anchor need not belong to the finite marked set, and
no global cap on that set is needed. Arbitrary natural D and empty windows
are included. These finite upper bounds do not resolve isolation or the
registered H2/root question.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LateForwardWindowA0bd

open Finset Erdos1191.EndpointTriangle
open LowAnnularWeightBridge0366 AssignedProxyWeightCCA8

private theorem late_horizon_bounds (i a : ℕ) (cutoff : 4 ^ i < a) :
    i ≤ horizonIndex a - 1 ∧
      4 ^ (horizonIndex a - 1) < a ∧
      a ≤ 4 ^ (horizonIndex a - 1 + 1) := by
  have apos : 0 < a := (Nat.pow_pos (by decide : 0 < 4) (n := i)).trans cutoff
  obtain ⟨hle, hlt⟩ := horizon_index_bounds a apos
  have hindex : i < horizonIndex a := by
    by_contra hn
    have hrev : horizonIndex a ≤ i := by omega
    have hpow : (4 : ℕ) ^ horizonIndex a ≤ 4 ^ i :=
      Nat.pow_le_pow_right (by decide : 0 < 4) hrev
    omega
  have hsucc : horizonIndex a - 1 + 1 = horizonIndex a := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [← hsucc, Nat.pow_succ] at hlt
    omega
  · simpa only [hsucc] using hle

/-- The original eventual means control the proxy mass of every finite
marked forward window above a sufficiently late cutoff. -/
theorem actual_late_forward_proxy_mass_upper
    (b : ℕ → ℕ) (code : Consistent b) (P : Finset ℕ)
    (m M J i a s D : ℕ) (hP : ∀ c ∈ P, Mark b c)
    (late : 2 * (J + 1) ≤ i + 1) (cutoff : 4 ^ i < a)
    (lower : ∀ k ≥ J, 4 ^ k ≤ m * value b (4 ^ k))
    (upper : ∀ k ≥ J, value b (4 ^ k) ≤ M * 4 ^ k) :
    i * (∑ c ∈ P.filter (fun c => a < c ∧ c ≤ 4 ^ s * a),
      proxyWeight D c) ^ 2 ≤
      4 * (1067008 * m ^ 2 * M ^ 2 + 1) * (s + 1) ^ 2 * D ^ 2 := by
  classical
  let S := P.filter (fun c => a < c ∧ c ≤ 4 ^ s * a)
  let t := horizonIndex a - 1
  obtain ⟨hit, hlo, hia⟩ := late_horizon_bounds i a cutoff
  change i ≤ t at hit
  change 4 ^ t < a at hlo
  change a ≤ 4 ^ (t + 1) at hia
  have hsub : S ⊆ annulus b t (t + s + 1) := by
    intro c hc
    obtain ⟨hcP, hac, hca⟩ := mem_filter.mp hc
    apply mem_filter.mpr
    refine ⟨in_prefix.mpr ⟨⟨?_, ?_⟩, hP c hcP⟩, hlo.trans hac⟩
    · omega
    · calc
        c ≤ 4 ^ s * a := hca
        _ ≤ 4 ^ s * 4 ^ (t + 1) := Nat.mul_le_mul_left _ hia
        _ = 4 ^ (t + s + 1) := by
          rw [← pow_add]
          congr 1
          omega
  have hsum : (∑ c ∈ S, proxyWeight D c) ≤
      ∑ c ∈ annulus b t (t + s + 1), proxyWeight D c :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hsquare : (∑ c ∈ S, proxyWeight D c) ^ 2 ≤
      (∑ c ∈ annulus b t (t + s + 1), proxyWeight D c) ^ 2 := by
    simpa only [Nat.pow_two] using Nat.mul_le_mul hsum hsum
  have hmass := AnnularUpperMass0366.actual_annular_proxy_mass_upper
    b code m M J t (t + s + 1) D (by omega) (by omega) lower upper
  have hwidth : t + s + 1 - t = s + 1 := by omega
  rw [hwidth] at hmass
  exact (Nat.mul_le_mul hit hsquare).trans hmass

/-- An explicit integer allowance obtained from the original eventual
means. Positivity of the divisor follows from the existing late premise. -/
theorem actual_late_forward_proxy_allowance
    (b : ℕ → ℕ) (code : Consistent b) (P : Finset ℕ)
    (m M J i a s D : ℕ) (hP : ∀ c ∈ P, Mark b c)
    (late : 2 * (J + 1) ≤ i + 1) (cutoff : 4 ^ i < a)
    (lower : ∀ k ≥ J, 4 ^ k ≤ m * value b (4 ^ k))
    (upper : ∀ k ≥ J, value b (4 ^ k) ≤ M * 4 ^ k) :
    (∑ c ∈ P.filter (fun c => a < c ∧ c ≤ 4 ^ s * a), proxyWeight D c) ≤
      Nat.sqrt ((4 * (1067008 * m ^ 2 * M ^ 2 + 1) *
        (s + 1) ^ 2 * D ^ 2) / i) := by
  have hi : 0 < i := by omega
  have hbound := actual_late_forward_proxy_mass_upper
    b code P m M J i a s D hP late cutoff lower upper
  apply Nat.le_sqrt'.2
  apply (Nat.le_div_iff_mul_le hi).2
  simpa only [Nat.mul_comm] using hbound

end LateForwardWindowA0bd
