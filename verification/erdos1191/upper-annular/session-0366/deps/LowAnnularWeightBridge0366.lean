import Mathlib
import EndpointScale
import lemmas.AssignedProxyWeightCCA8

/-!
Actual low-annulus weights for the finite Erdős 1191 endpoint criterion.

Session `sess-20261211-2239-0366` supplies this finite annular application of
the original W96/W9061606 dyadic mass comparison and endpoint capacity. The
low-weight criterion and constructive proxy are due to c022 and cca8, with
the surrounding regularity development due to 3727, 6b31 and 7759. The
original mark predicate, natural division and square-root weights remain
unchanged. These are research-support interfaces, not a registered H2 or
root solution, a numerical-test verdict, or an isolation estimate.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LowAnnularWeightBridge0366

open Finset Erdos1191.EndpointTriangle Erdos1191.EndpointScale

/-- Actual marked endpoints in the half-open physical annulus `(4^i,4^j]`. -/
noncomputable def annulus (b : ℕ → ℕ) (i j : ℕ) : Finset ℕ :=
  (markPrefix b (4 ^ j)).filter (fun a => 4 ^ i < a)

/-- Intermediate prefix counts put over the common horizon `4^K`. -/
noncomputable def prefixMass (b : ℕ → ℕ) (i j K : ℕ) : ℕ :=
  ∑ t ∈ Ico i j, 2 ^ (K - (t + 1)) * count b (t + 1)

/-- The exact natural proxy mass used by the c022 local-horizon criterion. -/
noncomputable def proxyMass (b : ℕ → ℕ) (i j K : ℕ) : ℕ :=
  ∑ a ∈ annulus b i j, AssignedProxyWeightCCA8.proxyWeight (2 ^ K) a

private theorem square_pow_two (K : ℕ) : ((2 : ℕ) ^ K) ^ 2 = 4 ^ K := by
  rw [← pow_mul, Nat.mul_comm K 2, pow_mul]
  rfl

private theorem prefix_partition (b : ℕ → ℕ) (i j r : ℕ)
    (hir : i ≤ r) (hrj : r ≤ j) :
    count b r =
      ((annulus b i j).filter (fun a => a ≤ 4 ^ r)).card + count b i := by
  classical
  have hirpow : (4 : ℕ) ^ i ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) hir
  have hrjpow : (4 : ℕ) ^ r ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hrj
  have hlarge :
      (markPrefix b (4 ^ r)).filter (fun a => 4 ^ i < a) =
        (annulus b i j).filter (fun a => a ≤ 4 ^ r) := by
    ext a
    simp only [annulus, mem_filter, in_prefix]
    constructor
    · rintro ⟨⟨⟨hapos, har⟩, ham⟩, hai⟩
      exact ⟨⟨⟨⟨hapos, har.trans hrjpow⟩, ham⟩, hai⟩, har⟩
    · rintro ⟨⟨⟨⟨hapos, _haj⟩, ham⟩, hai⟩, har⟩
      exact ⟨⟨⟨hapos, har⟩, ham⟩, hai⟩
  have hsmall :
      (markPrefix b (4 ^ r)).filter (fun a => ¬4 ^ i < a) =
        markPrefix b (4 ^ i) := by
    ext a
    simp only [mem_filter, in_prefix, not_lt]
    constructor
    · rintro ⟨⟨⟨hapos, _har⟩, ham⟩, hai⟩
      exact ⟨⟨hapos, hai⟩, ham⟩
    · rintro ⟨⟨hapos, hai⟩, ham⟩
      exact ⟨⟨⟨hapos, hai.trans hirpow⟩, ham⟩, hai⟩
  have hsplit := card_filter_add_card_filter_not
    (s := markPrefix b (4 ^ r)) (fun a => 4 ^ i < a)
  rw [hlarge, hsmall] at hsplit
  exact hsplit.symm

private theorem geometric_interval (i j K : ℕ) (hij : i ≤ j) (hjK : j ≤ K) :
    (∑ t ∈ Ico i j, (2 : ℕ) ^ (K - (t + 1))) + 2 ^ (K - j) =
      2 ^ (K - i) := by
  induction j generalizing i K with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      simp
  | succ j ih =>
      by_cases hij' : i ≤ j
      · have hprev := ih i K hij' (show j ≤ K by omega)
        have hpower : (2 : ℕ) ^ (K - j) =
            2 ^ (K - (j + 1)) + 2 ^ (K - (j + 1)) := by
          rw [show K - j = K - (j + 1) + 1 by omega, pow_succ]
          omega
        rw [sum_Ico_succ_top hij']
        rw [hpower] at hprev
        omega
      · have hi : i = j + 1 := by omega
        subst i
        simp

private theorem annular_history_le_proxy (b : ℕ → ℕ) (i j K : ℕ)
    (hjK : j ≤ K) :
    (∑ t ∈ Ico i j, 2 ^ (K - (t + 1)) *
      ((annulus b i j).filter (fun a => a ≤ 4 ^ (t + 1))).card) ≤
        2 * proxyMass b i j K := by
  classical
  let f (s : ℕ) :=
    (2 : ℕ) ^ s * ((annulus b i j).filter (fun a => a ≤ 4 ^ (K - s))).card
  have hinj (x : ℕ) (hx : x ∈ Ico i j) (y : ℕ) (hy : y ∈ Ico i j)
      (heq : K - (x + 1) = K - (y + 1)) : x = y := by
    have hxj := (mem_Ico.mp hx).2
    have hyj := (mem_Ico.mp hy).2
    omega
  have hsub : (Ico i j).image (fun t => K - (t + 1)) ⊆ range (K + 1) := by
    intro s hs
    obtain ⟨t, _ht, rfl⟩ := mem_image.mp hs
    apply mem_range.mpr
    omega
  have hmass := (Erdos1191.DyadicMass.mass_bounds (annulus b i j) K
    (fun a ha => (in_prefix.mp (mem_filter.mp ha).1).1.1)).2
  have hfull : (∑ s ∈ range (K + 1), f s) ≤ 2 * proxyMass b i j K := by
    simpa only [f, proxyMass, AssignedProxyWeightCCA8.proxyWeight, square_pow_two]
      using hmass
  calc
    _ = ∑ t ∈ Ico i j, f (K - (t + 1)) := by
      apply sum_congr rfl
      intro t ht
      have htj := (mem_Ico.mp ht).2
      dsimp [f]
      rw [show K - (K - (t + 1)) = t + 1 by omega]
    _ = ∑ s ∈ (Ico i j).image (fun t => K - (t + 1)), f s :=
      (sum_image hinj).symm
    _ ≤ ∑ s ∈ range (K + 1), f s :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; exact Nat.zero_le _)
    _ ≤ 2 * proxyMass b i j K := hfull

/-- The low-annulus proxy mass controls all intermediate prefix counts after
retaining the exact contribution of the excluded initial prefix. -/
theorem annular_prefix_le_proxy (b : ℕ → ℕ) (i j K : ℕ)
    (hij : i ≤ j) (hjK : j ≤ K) :
    prefixMass b i j K ≤
      2 * proxyMass b i j K + 2 ^ (K - i) * count b i := by
  classical
  have hgeom : (∑ t ∈ Ico i j, (2 : ℕ) ^ (K - (t + 1))) ≤ 2 ^ (K - i) := by
    exact Nat.le.intro (geometric_interval i j K hij hjK)
  have hsplit : prefixMass b i j K =
      (∑ t ∈ Ico i j, 2 ^ (K - (t + 1)) *
        ((annulus b i j).filter (fun a => a ≤ 4 ^ (t + 1))).card) +
      (∑ t ∈ Ico i j, 2 ^ (K - (t + 1))) * count b i := by
    unfold prefixMass
    calc
      _ = ∑ t ∈ Ico i j, 2 ^ (K - (t + 1)) *
          (((annulus b i j).filter (fun a => a ≤ 4 ^ (t + 1))).card + count b i) := by
        apply sum_congr rfl
        intro t ht
        obtain ⟨hit, htj⟩ := mem_Ico.mp ht
        rw [prefix_partition b i j (t + 1) (by omega) (by omega)]
      _ = _ := by
        simp_rw [Nat.mul_add]
        rw [sum_add_distrib, sum_mul]
  rw [hsplit]
  exact Nat.add_le_add (annular_history_le_proxy b i j K hjK)
    (Nat.mul_le_mul_right (count b i) hgeom)

private theorem prefix_capacity (b : ℕ → ℕ) (code : Consistent b) (i : ℕ) :
    count b i ≤ 2 * 2 ^ i := by
  have hcapacity := interval_capacity b code (markPrefix b (4 ^ i)) (4 ^ i)
    (fun a ha => (in_prefix.mp ha).2)
    (fun a _ha c hc => (Nat.sub_le c a).trans (in_prefix.mp hc).1.2)
  change (count b i) ^ 2 ≤ count b i + 2 * 4 ^ i at hcapacity
  have hpositive : 0 < (2 : ℕ) ^ i := Nat.pow_pos (by decide)
  have hsquare := square_pow_two i
  by_contra hnot
  have hlarge : 2 * 2 ^ i + 1 ≤ count b i := by omega
  have hright := Nat.mul_le_mul_right (count b i) hlarge
  have hleft := Nat.mul_le_mul_left (2 * 2 ^ i) hlarge
  nlinarith only [hcapacity, hpositive, hsquare, hright, hleft]

/-- Original-code Sidon capacity makes the initial-prefix correction at most
twice the common scale. No mean, density or lower-mass assumption is used. -/
theorem annular_prefix_le_corrected_proxy (b : ℕ → ℕ) (code : Consistent b)
    (i j K : ℕ) (hij : i ≤ j) (hjK : j ≤ K) :
    prefixMass b i j K ≤ 2 * (proxyMass b i j K + 2 ^ K) := by
  have hscaled : 2 ^ (K - i) * count b i ≤ 2 * 2 ^ K := by
    calc
      _ ≤ 2 ^ (K - i) * (2 * 2 ^ i) :=
        Nat.mul_le_mul_left _ (prefix_capacity b code i)
      _ = 2 * (2 ^ (K - i) * 2 ^ i) := by ring
      _ = 2 * 2 ^ K := by
        rw [← pow_add, Nat.sub_add_cancel (hij.trans hjK)]
  calc
    prefixMass b i j K ≤
        2 * proxyMass b i j K + 2 ^ (K - i) * count b i :=
      annular_prefix_le_proxy b i j K hij hjK
    _ ≤ 2 * proxyMass b i j K + 2 * 2 ^ K := Nat.add_le_add_left hscaled _
    _ = 2 * (proxyMass b i j K + 2 ^ K) := by ring

end LowAnnularWeightBridge0366
