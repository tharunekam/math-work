import lemmas.EndpointRegularityCertificate7759

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ActualCodeSignatures7759

theorem exact_endpoint_value (b : Nat → Nat) (N : Nat) :
    EndpointWeightCore7759.endpointMass b N =
      ∑ i ∈ Finset.Icc 1 N, Nat.sqrt (N / b i) :=
  EndpointFinsetBridge7759.endpointMass_eq_value b N

theorem exact_population_aggregate (b : Nat → Nat) (k : Nat) :
    DyadicShellIdentity7759.cumulative
        (fun j => EndpointWeightCore7759.population b (4 ^ j)) k =
      Erdos1191.EndpointScale.aggregate b k :=
  EndpointFinsetBridge7759.cumulative_population_eq_aggregate b k

theorem exact_actual_product (b : Nat → Nat)
    (code : ∀ i j x y : Nat, 0 < i → 0 < j → 0 < b i → 0 < b j →
      (x = b i ∨ x = b i + i) → (y = b j ∨ y = b j + j) →
      x < y → b (y - x) = x)
    (m M j : Nat) (hj : 0 < j)
    (lo : 4 ^ (j - 1) ≤ m * (∑ i ∈ Finset.Icc 1 (4 ^ (j - 1)),
      Nat.sqrt (4 ^ (j - 1) / b i)))
    (hi : (∑ i ∈ Finset.Icc 1 (4 ^ j), Nat.sqrt (4 ^ j / b i)) ≤ M * 4 ^ j) :
    4 ^ j ≤ 2 * m * Erdos1191.EndpointScale.count b j *
        Erdos1191.EndpointScale.aggregate b j ∧
    Erdos1191.EndpointScale.count b j * Erdos1191.EndpointScale.aggregate b j ≤
        8 * M * 4 ^ j :=
  EndpointProductBand7759.product_band b code m M j hj lo hi

theorem exact_actual_interval (b : Nat → Nat)
    (code : ∀ i j x y : Nat, 0 < i → 0 < j → 0 < b i → 0 < b j →
      (x = b i ∨ x = b i + i) → (y = b j ∨ y = b j + j) →
      x < y → b (y - x) = x)
    (m M K start : Nat) (hpositive : 1 ≤ start) (hstart : start ≤ K + 1)
    (lo : ∀ j, start ≤ j → j ≤ K →
      4 ^ (j - 1) ≤ m * (∑ i ∈ Finset.Icc 1 (4 ^ (j - 1)),
        Nat.sqrt (4 ^ (j - 1) / b i)))
    (hi : ∀ j, start ≤ j → j ≤ K →
      (∑ i ∈ Finset.Icc 1 (4 ^ j), Nat.sqrt (4 ^ j / b i)) ≤ M * 4 ^ j) :
    4 ^ K * (K + 1 - start) ≤
        2 * m * ((Erdos1191.EndpointScale.aggregate b K) ^ 2 -
          (DyadicSquareBridge7759.before
            (fun j => Erdos1191.EndpointScale.count b j) K start) ^ 2) ∧
    (Erdos1191.EndpointScale.aggregate b K) ^ 2 -
        (DyadicSquareBridge7759.before
          (fun j => Erdos1191.EndpointScale.count b j) K start) ^ 2 ≤
          16 * M * 4 ^ K * (K + 1 - start) :=
  EndpointRegularityCertificate7759.interval_certificate b code m M K start
    hpositive hstart lo hi

end ActualCodeSignatures7759
