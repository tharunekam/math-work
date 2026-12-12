import Mathlib
import AnnularUpperShell0366

/-!
Finite upper mass on the original variable-width Erdős 1191 annulus.

Session `sess-20261211-2239-0366` supplies the exact shell partition and
second finite Cauchy argument. Preserve W96/W9061606, 3727, 6b31, 19c7,
b52e, e7c4, polarized-9c42, cca8, c022, 7759, l8f5, and all earlier
mathematical attribution. The annulus, endpoint value and natural proxy
weights are unchanged. The result derives its upper mass from the original
eventual means, includes arbitrary natural weight scale and empty annuli,
and makes no isolation, registered H2/root or publication claim.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AnnularUpperMass0366

open Finset Erdos1191.EndpointTriangle
open LowAnnularWeightBridge0366 AssignedProxyWeightCCA8

private theorem annulus_self (b : ℕ → ℕ) (i : ℕ) :
    annulus b i i = ∅ := by
  classical
  ext a
  simp only [annulus, mem_filter, in_prefix, Finset.notMem_empty, iff_false]
  rintro ⟨⟨⟨_hpos, hupper⟩, _hmark⟩, hlower⟩
  exact (not_lt_of_ge hupper) hlower

private theorem annulus_succ (b : ℕ → ℕ) (i j : ℕ) (hij : i ≤ j) :
    annulus b i (j + 1) = annulus b i j ∪ annulus b j (j + 1) := by
  classical
  have hlow : (4 : ℕ) ^ i ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hij
  have htop : (4 : ℕ) ^ j ≤ 4 ^ (j + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_succ j)
  ext a
  simp only [annulus, mem_union, mem_filter, in_prefix]
  constructor
  · rintro ⟨⟨⟨hpos, haupper⟩, hmark⟩, halower⟩
    by_cases hamid : a ≤ 4 ^ j
    · exact Or.inl ⟨⟨⟨hpos, hamid⟩, hmark⟩, halower⟩
    · exact Or.inr ⟨⟨⟨hpos, haupper⟩, hmark⟩, lt_of_not_ge hamid⟩
  · rintro (⟨⟨⟨hpos, hamid⟩, hmark⟩, halower⟩ |
      ⟨⟨⟨hpos, haupper⟩, hmark⟩, hamid⟩)
    · exact ⟨⟨⟨hpos, hamid.trans htop⟩, hmark⟩, halower⟩
    · exact ⟨⟨⟨hpos, haupper⟩, hmark⟩, hlow.trans_lt hamid⟩

private theorem annulus_succ_disjoint (b : ℕ → ℕ) (i j : ℕ) :
    Disjoint (annulus b i j) (annulus b j (j + 1)) := by
  classical
  apply disjoint_left.mpr
  intro a ha hb
  have hupper := (in_prefix.mp (mem_filter.mp ha).1).1.2
  have hlower := (mem_filter.mp hb).2
  exact (not_lt_of_ge hupper) hlower

/-- Any natural weight on the actual annulus is the sum of its masses on
the disjoint physical shells `(4^t,4^(t+1)]`, including an empty interval. -/
theorem annular_sum_eq_sum_shells (b : ℕ → ℕ) (f : ℕ → ℕ)
    (i j : ℕ) (hij : i ≤ j) :
    (∑ a ∈ annulus b i j, f a) =
      ∑ t ∈ Ico i j, ∑ a ∈ annulus b t (t + 1), f a := by
  classical
  induction j generalizing i with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      simp [annulus_self]
  | succ j ih =>
      by_cases hij' : i ≤ j
      · rw [annulus_succ b i j hij', sum_union (annulus_succ_disjoint b i j),
          ih i hij', sum_Ico_succ_top hij']
      · have hi : i = j + 1 := by omega
        subst i
        simp [annulus_self]

/-- The original eventual lower and upper means bound the actual proxy
mass on any sufficiently late annulus. No desired profile or positive
weight-scale premise is introduced. -/
theorem actual_annular_proxy_mass_upper (b : ℕ → ℕ) (code : Consistent b)
    (m M J i j D : ℕ) (hij : i ≤ j) (late : 2 * (J + 1) ≤ i + 1)
    (lower : ∀ k ≥ J, 4 ^ k ≤ m * value b (4 ^ k))
    (upper : ∀ k ≥ J, value b (4 ^ k) ≤ M * 4 ^ k) :
    i * (∑ a ∈ annulus b i j, proxyWeight D a) ^ 2 ≤
      4 * (1067008 * m ^ 2 * M ^ 2 + 1) * (j - i) ^ 2 * D ^ 2 := by
  classical
  let A : ℕ := 1067008 * m ^ 2 * M ^ 2 + 1
  let X (t : ℕ) : ℕ := ∑ a ∈ annulus b t (t + 1), proxyWeight D a
  have hpoint : ∀ t ∈ Ico i j, i * (X t) ^ 2 ≤ 4 * A * D ^ 2 := by
    intro t ht
    have hit : i ≤ t := (mem_Ico.mp ht).1
    calc
      i * (X t) ^ 2 ≤ (t + 1) * (X t) ^ 2 :=
        Nat.mul_le_mul_right _ (by omega)
      _ ≤ 4 * A * D ^ 2 :=
        AnnularUpperShell0366.shell_mass_upper b code m M J t D
          (by omega) lower upper
  have hcauchy : (∑ t ∈ Ico i j, X t) ^ 2 ≤
      (j - i) * (∑ t ∈ Ico i j, (X t) ^ 2) := by
    simpa using sum_mul_sq_le_sq_mul_sq (Ico i j) (fun _t => (1 : ℕ)) X
  have hsum : i * (∑ t ∈ Ico i j, (X t) ^ 2) ≤
      (j - i) * (4 * A * D ^ 2) := by
    calc
      _ = ∑ t ∈ Ico i j, i * (X t) ^ 2 := by rw [mul_sum]
      _ ≤ ∑ _t ∈ Ico i j, 4 * A * D ^ 2 := sum_le_sum hpoint
      _ = _ := by simp
  rw [annular_sum_eq_sum_shells b (proxyWeight D) i j hij]
  change i * (∑ t ∈ Ico i j, X t) ^ 2 ≤ 4 * A * (j - i) ^ 2 * D ^ 2
  calc
    _ ≤ i * ((j - i) * (∑ t ∈ Ico i j, (X t) ^ 2)) :=
      Nat.mul_le_mul_left i hcauchy
    _ = (j - i) * (i * (∑ t ∈ Ico i j, (X t) ^ 2)) := by ring
    _ ≤ (j - i) * ((j - i) * (4 * A * D ^ 2)) :=
      Nat.mul_le_mul_left (j - i) hsum
    _ = _ := by ring

end AnnularUpperMass0366
