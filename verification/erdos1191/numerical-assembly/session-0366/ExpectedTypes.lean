import AnnularHorizonAssembly0366

/-!
Independent contracts for the actual finite annular numerical assembly.

The statistical and outer contracts expand the original marked annulus and
natural proxy mass. The outer premise is only original consistency and the
original eventual lower and upper dyadic means. A global upper cap, positive
parameters, the scalar test and the restricted/full horizon counts are outputs.
These contracts assert no isolation estimate or registered H2/root result.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace NumericalAssemblyExpected0366

theorem annulus_card_le (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (i j : ℕ) :
    ((Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ j)).filter
      (fun a => (4 : ℕ) ^ i < a)).card ≤ 2 * (2 : ℕ) ^ j :=
  AnnularStatistics0366.annulus_card_le b code i j

theorem proxy_square_le (i K a : ℕ) (hiK : i ≤ K) (ha : (4 : ℕ) ^ i ≤ a) :
    (AssignedProxyWeightCCA8.proxyWeight ((2 : ℕ) ^ K) a) ^ 2 ≤ (4 : ℕ) ^ (K - i) :=
  AnnularStatistics0366.proxy_square_le i K a hiK ha

theorem annular_proxy_second_moment_le (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (i j K : ℕ)
    (hij : i ≤ j) (hjK : j ≤ K) :
    (∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ j)).filter
      (fun a => (4 : ℕ) ^ i < a),
      (AssignedProxyWeightCCA8.proxyWeight ((2 : ℕ) ^ K) a) ^ 2) ≤
        2 * (2 : ℕ) ^ j * (4 : ℕ) ^ (K - i) :=
  AnnularStatistics0366.annular_proxy_second_moment_le b code i j K hij hjK

theorem aligned_low_mass (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (m J t : ℕ)
    (ht : 0 < t) (hJ : J ≤ 7 * t) (hwide : 4268032 * m ^ 2 ≤ 8 * t)
    (lower : ∀ j ≥ J,
      (4 : ℕ) ^ j ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ j)) :
    (8 * t) * ((2 : ℕ) ^ (8 * t)) ^ 2 ≤
      4268032 * m ^ 2 *
        (∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ (8 * t))).filter
          (fun a => (4 : ℕ) ^ (7 * t) < a),
          AssignedProxyWeightCCA8.proxyWeight ((2 : ℕ) ^ (8 * t)) a) ^ 2 :=
  AnnularStatistics0366.aligned_low_mass b code m J t ht hJ hwide lower

theorem aligned_low_second_moment_le (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (t : ℕ) :
    (∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ (8 * t))).filter
      (fun a => (4 : ℕ) ^ (7 * t) < a),
      (AssignedProxyWeightCCA8.proxyWeight ((2 : ℕ) ^ (8 * t)) a) ^ 2) ≤
        2 * (2 : ℕ) ^ (10 * t) :=
  AnnularStatistics0366.aligned_low_second_moment_le b code t

theorem aligned_minimum_proxy_square_le (t : ℕ) :
    (AssignedProxyWeightCCA8.proxyWeight ((2 : ℕ) ^ (8 * t))
      ((4 : ℕ) ^ (7 * t) + 1)) ^ 2 ≤ (2 : ℕ) ^ (2 * t) :=
  AnnularStatistics0366.aligned_minimum_proxy_square_le t

theorem aligned_remote_population_le (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (t : ℕ) :
    (∑ z ∈ Finset.Ico ((4 : ℕ) ^ (2 * t)) ((4 : ℕ) ^ (4 * t)),
      ((Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ (12 * t))).filter
        (fun x => z * (4 : ℕ) ^ (8 * t) < x ∧
          x ≤ (z + 1) * (4 : ℕ) ^ (8 * t))).card) ≤
        2 * (2 : ℕ) ^ (12 * t) :=
  AnnularStatistics0366.aligned_remote_population_le b code t

theorem aligned_error_bound (t N V M : ℕ)
    (hN : N ≤ 2 * (2 : ℕ) ^ (12 * t))
    (hV : V ≤ 2 * (2 : ℕ) ^ (10 * t))
    (hM : M ^ 2 ≤ (2 : ℕ) ^ (2 * t)) :
    let D := (2 : ℕ) ^ (8 * t)
    let H := (4 : ℕ) ^ (8 * t)
    WeightedSumsetLowerC022.binCount (2 * H - 1) D *
        ((N + 2 * D) * V + 2 * (N + D) * D * M ^ 2) ≤
      28 * D ^ 2 * H :=
  AnnularNumericalTest0366.aligned_error_bound t N V M hN hV hM

theorem scalar_test (h D H B C U W V M N Z : ℕ)
    (hB : 0 < B) (hC : 0 < C) (hU : 0 < U) (hD : 0 < D)
    (hH : H = D ^ 2)
    (hhuge : 2 * (25600 * U * C * B ^ 2) ≤ h)
    (hlow : h * D ^ 2 ≤ C * W ^ 2)
    (hremote : H ≤ B * Z)
    (herror : WeightedSumsetLowerC022.binCount (2 * H - 1) D *
        ((N + 2 * D) * V + 2 * (N + D) * D * M ^ 2) ≤ 28 * D ^ 2 * H) :
    let T := 25600 * U * C * B ^ 2
    let s := h / (2 * T)
    let q := 512 * B * C
    let r := h / (q * U)
    let Q := WeightedSumsetLowerC022.binCount (2 * H - 1) D
    let F := LocalHorizonAllowanceC022.allowance D U s
    let L := Q *
      (q * ((N + 2 * D) * V + 2 * (N + D) * D * M ^ 2 + 4 * D * (W * F)) +
        16 * D * D ^ 2 * ((h + 1) + (q * U - 1) * (r - 1)))
    0 < s ∧ 0 < r ∧ 1 ≤ q * U ∧
      16 * L ≤ 11 * (q * (W ^ 2 * Z)) ∧ L < q * (W ^ 2 * Z) :=
  AnnularNumericalTest0366.scalar_test h D H B C U W V M N Z
    hB hC hU hD hH hhuge hlow hremote herror

theorem actual_annular_horizons (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (m M J : ℕ)
    (lower : ∀ e ≥ J,
      (4 : ℕ) ^ e ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ e))
    (upper : ∀ e ≥ J,
      Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ e) ≤ M * (4 : ℕ) ^ e) :
    ∃ w U L : ℕ, 0 < w ∧ 0 < U ∧
      (∀ e : ℕ, Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ e) ≤ U * (4 : ℕ) ^ e) ∧
      ∀ ell : ℕ, L ≤ ell →
        let t := w * ell
        let h := 8 * t
        let H := (4 : ℕ) ^ h
        let D := (2 : ℕ) ^ h
        let P := (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ (8 * t))).filter
          (fun a => (4 : ℕ) ^ (7 * t) < a)
        let A := Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ (12 * t))
        let I := Finset.Ico ((4 : ℕ) ^ (2 * t)) ((4 : ℕ) ^ (4 * t))
        let R := fun z : ℕ => A.filter (fun x => z * H < x ∧ x ≤ (z + 1) * H)
        let mcut := (4 : ℕ) ^ (7 * t) + 1
        let C := 4268032 * m ^ 2
        let B := 100032 * m ^ 2 * w
        let T := 25600 * U * C * B ^ 2
        let q := 512 * B * C
        let s := h / (2 * T)
        let r := h / (q * U)
        0 < s ∧ 0 < r ∧
          ProfileHorizonBridgeC022.test I P R H D D h mcut
            (LocalHorizonAllowanceC022.allowance D U s) 1 q U r ∧
          r ≤ (SeparatedHorizonCountC022.goodHorizons b
            (SeparatedMixingC022.separated I P R D ((4 : ℕ) ^ s)) 1 q).card ∧
          r ≤ (ProfileHorizonBridgeC022.fullGood b h 1 q).card :=
  AnnularHorizonAssembly0366.actual_annular_horizons b code m M J lower upper

end NumericalAssemblyExpected0366
