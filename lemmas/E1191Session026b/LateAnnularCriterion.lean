import LowAnnulus
import LateForwardWindow
import lemmas.ProfileHorizonBridgeC022

/-!
# A localized late-annular criterion for original endpoint means

Session `sess-20261214-0607-026b` combines the localized occupied-horizon
budget with a0bd's verified late forward-window allowance. The original
endpoint code, marks, floor proxies, separated low pairs, remote bins and
strict collision budget are unchanged. The full endpoint conclusion is
restricted to the actual exponent interval `(i,j]`.

The endpoint formulation is due to W96/W9061606, with support from 3727,
6b31, 19c7, b52e, e7c4, polarized-9c42, cca8, c022, 7759, l8f5 and 0366.
Preserve their definitions, mathematics, proofs and all earlier credit.
This finite conditional criterion does not discharge its strict numerical
premise or resolve the logarithmic isolation obstruction or registered H2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LateAnnularCriterion026b

open Finset AssignedProxyWeightCCA8 AssignedHorizonMassCCA8
  AssignedHorizonConcentrationCCA8 SeparatedMixingC022
  SeparatedHorizonCountC022

/-- The original-gap fibers assigned above `4^i` and at most `4^j` give
distinct full endpoint means in exactly the exponent interval `(i,j]`. -/
theorem restricted_to_annular_full
    (b : ℕ → ℕ) (code : Erdos1191.EndpointTriangle.Consistent b)
    (E : Finset (ℕ × ℕ)) (i j p q : ℕ)
    (hmarks : ∀ e ∈ E,
      Erdos1191.EndpointTriangle.Mark b e.1 ∧
      Erdos1191.EndpointTriangle.Mark b e.2 ∧ e.1 < e.2)
    (hband : ∀ e ∈ E, 4 ^ i < e.2 ∧ e.2 ≤ 4 ^ j) :
    (goodHorizons b E p q).card ≤
      ((Ioc i j).filter (fun k =>
        p * 4 ^ k ≤ q * Erdos1191.EndpointTriangle.value b (4 ^ k))).card := by
  classical
  apply Nat.le_trans _
    (card_image_le (f := fun k : ℕ => 4 ^ k)
      (s := (Ioc i j).filter (fun k =>
        p * 4 ^ k ≤ q * Erdos1191.EndpointTriangle.value b (4 ^ k))))
  apply card_le_card
  intro N hN
  obtain ⟨hocc, hgood⟩ := mem_filter.mp hN
  obtain ⟨e, he, rfl⟩ := mem_image.mp hocc
  have hindex := LowAnnulus026b.horizon_index_mem_Ioc
    (hband e he).1 (hband e he).2
  have hpos (z : ℕ × ℕ) (hz : z ∈ E) : 0 < z.2 :=
    Nat.lt_of_le_of_lt (Nat.zero_le z.1) (hmarks z hz).2.2
  refine mem_image.mpr
    ⟨horizonIndex e.2, mem_filter.mpr ⟨hindex, ?_⟩, rfl⟩
  apply hgood.trans
  apply Nat.mul_le_mul_left
  apply gapMass_le_endpointMass code
  · exact fun z hz => hmarks z (mem_filter.mp hz).1
  · intro z hz
    obtain ⟨hmem, heq⟩ := mem_filter.mp hz
    rw [← heq]
    exact (horizon_index_bounds z.2 (hpos z hmem)).1

/-- The original eventual two-sided means provide the literal late-window
allowance. With the unchanged bin geometry and the displayed strict test,
the conclusion counts restricted original-gap fibers and full endpoint
means only in the occupied exponent band. No initial global mean cap or
separate local-mass estimate is assumed. -/
theorem actual_late_annular_good_horizons
    (b : ℕ → ℕ) (code : Erdos1191.EndpointTriangle.Consistent b)
    (I P : Finset ℕ) (R : ℕ → Finset ℕ) (B : ℕ → ℕ)
    (m M J i j H K D s p q r : ℕ)
    (hH : 0 < H) (hHj : H ≤ 4 ^ j)
    (hP : ∀ a ∈ P, Erdos1191.EndpointTriangle.Mark b a)
    (hPb : ∀ a ∈ P, 4 ^ i < a ∧ a ≤ H)
    (late : 2 * (J + 1) ≤ i + 1)
    (hR : ∀ z ∈ I, ∀ x ∈ R z, Erdos1191.EndpointTriangle.Mark b x)
    (hRb : ∀ z ∈ I, ∀ x ∈ R z, B z < x ∧ x ≤ B z + H)
    (hfar : ∀ z ∈ I, H ≤ B z)
    (hdis : ∀ z ∈ I, ∀ v ∈ I, ∀ x ∈ R z, x ∈ R v → z = v)
    (lower : ∀ k ≥ J,
      4 ^ k ≤ m * Erdos1191.EndpointTriangle.value b (4 ^ k))
    (upper : ∀ k ≥ J,
      Erdos1191.EndpointTriangle.value b (4 ^ k) ≤ M * 4 ^ k)
    (hp : p ≤ q * M)
    (htest :
      let Q := WeightedSumsetLowerC022.binCount (2 * H - 1) K
      let W := ∑ a ∈ P, proxyWeight D a
      let V := ∑ a ∈ P, (proxyWeight D a) ^ 2
      let L := proxyWeight D (4 ^ i + 1)
      let n := ∑ z ∈ I, (R z).card
      let Z := ∑ z ∈ I, (R z).card ^ 2
      let F := Nat.sqrt ((4 * (1067008 * m ^ 2 * M ^ 2 + 1) *
        (s + 1) ^ 2 * D ^ 2) / i)
      Q * (q * ((n + 2 * K) * V + 2 * (n + K) * K * L ^ 2 +
        4 * K * (W * F)) +
        16 * K * D ^ 2 * (p * (j - i) + (q * M - p) * (r - 1))) <
          q * (W ^ 2 * Z)) :
    r ≤ (goodHorizons b (separated I P R K (4 ^ s)) p q).card ∧
      r ≤ ((Ioc i j).filter (fun k =>
        p * 4 ^ k ≤ q * Erdos1191.EndpointTriangle.value b (4 ^ k))).card := by
  classical
  let F := Nat.sqrt ((4 * (1067008 * m ^ 2 * M ^ 2 + 1) *
    (s + 1) ^ 2 * D ^ 2) / i)
  have hband (a : ℕ) (ha : a ∈ P) : 4 ^ i < a ∧ a ≤ 4 ^ j :=
    ⟨(hPb a ha).1, (hPb a ha).2.trans hHj⟩
  have hlow (a : ℕ) (ha : a ∈ P) : 1 ≤ a ∧ a ≤ H := by
    have hpow : 0 < (4 : ℕ) ^ i := Nat.pow_pos (by decide)
    have hlo := (hPb a ha).1
    exact ⟨by omega, (hPb a ha).2⟩
  have hf (a : ℕ) (ha : a ∈ P) :
      (∑ c ∈ P with a < c ∧ c ≤ 4 ^ s * a, proxyWeight D c) ≤ F := by
    exact LateForwardWindowA0bd.actual_late_forward_proxy_allowance
      b code P m M J i a s D hP late (hPb a ha).1 lower upper
  have hbudget := separated_budget code I P R (proxyWeight D) B H K (4 ^ s)
    (proxyWeight D (4 ^ i + 1)) F hH hP hlow hR hRb hfar hdis
    (fun a ha => ProfileHorizonBridgeC022.proxy_cap D
      (Nat.succ_pos (4 ^ i)) (Nat.succ_le_of_lt (hPb a ha).1)) hf
  let E := separated I P R K (4 ^ s)
  have mem (e : ℕ × ℕ) (he : e ∈ E) : e.1 ∈ P ∧ e.2 ∈ P ∧ e.1 < e.2 := by
    obtain ⟨prod, lt⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1
    exact ⟨(mem_product.mp prod).1, (mem_product.mp prod).2, lt⟩
  have marks (e : ℕ × ℕ) (he : e ∈ E) :
      Erdos1191.EndpointTriangle.Mark b e.1 ∧
      Erdos1191.EndpointTriangle.Mark b e.2 ∧ e.1 < e.2 :=
    ⟨hP _ (mem e he).1, hP _ (mem e he).2.1, (mem e he).2.2⟩
  have pairBand (e : ℕ × ℕ) (he : e ∈ E) : 4 ^ i < e.2 ∧ e.2 ≤ 4 ^ j :=
    hband e.2 (mem e he).2.1
  have hJi : J ≤ i := by omega
  have hocc : ∀ N ∈ occupied E, AssignedHorizonMassCCA8.endpointMass b N ≤ M * N := by
    intro N hN
    obtain ⟨e, he, rfl⟩ := mem_image.mp hN
    have hindex := LowAnnulus026b.horizon_index_mem_Ioc
      (pairBand e he).1 (pairBand e he).2
    change Erdos1191.EndpointTriangle.value b (4 ^ horizonIndex e.2) ≤
      M * 4 ^ horizonIndex e.2
    exact upper _ (hJi.trans (Nat.le_of_lt (mem_Ioc.mp hindex).1))
  have hr := LowAnnulus026b.force_annular_good_horizons code I P R
    K (4 ^ s) D i j p q M r
    (WeightedSumsetLowerC022.binCount (2 * H - 1) K)
    (∑ z ∈ I, (R z).card) (∑ a ∈ P, (proxyWeight D a) ^ 2)
    (proxyWeight D (4 ^ i + 1)) (∑ a ∈ P, proxyWeight D a) F
    (∑ z ∈ I, (R z).card ^ 2)
    hP hband hocc hp hbudget htest
  exact ⟨hr, hr.trans (restricted_to_annular_full b code E i j p q marks pairBand)⟩

end LateAnnularCriterion026b
