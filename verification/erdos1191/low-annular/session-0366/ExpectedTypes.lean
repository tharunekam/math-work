import LowAnnularProxyMass0366

/-!
Independent contracts for finite low-annulus proxy mass

Each conclusion uses the original marked endpoint finset and the original
natural proxy weight. The only mean premises concern the finite interval
`i <= t < j`. These contracts retain empty intervals and zero `m`, and assert
no numerical-test verdict, isolation estimate, registered H2, or root result.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LowAnnularExpectedTypes0366

theorem annulus_definition (b : ℕ → ℕ) (i j : ℕ) :
    LowAnnularWeightBridge0366.annulus b i j =
      (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ j)).filter
        (fun a => (4 : ℕ) ^ i < a) := rfl

theorem prefixMass_definition (b : ℕ → ℕ) (i j K : ℕ) :
    LowAnnularWeightBridge0366.prefixMass b i j K =
      ∑ t ∈ Finset.Ico i j, (2 : ℕ) ^ (K - (t + 1)) *
        (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ (t + 1))).card := rfl

theorem proxyMass_definition (b : ℕ → ℕ) (i j K : ℕ) :
    LowAnnularWeightBridge0366.proxyMass b i j K =
      ∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ j)).filter
        (fun a => (4 : ℕ) ^ i < a),
        AssignedProxyWeightCCA8.proxyWeight ((2 : ℕ) ^ K) a := rfl

theorem annular_prefix_le_proxy (b : ℕ → ℕ) (i j K : ℕ)
    (hij : i ≤ j) (hjK : j ≤ K) :
    (∑ t ∈ Finset.Ico i j, (2 : ℕ) ^ (K - (t + 1)) *
      (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ (t + 1))).card) ≤
      2 * (∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ j)).filter
        (fun a => (4 : ℕ) ^ i < a),
        AssignedProxyWeightCCA8.proxyWeight ((2 : ℕ) ^ K) a) +
      (2 : ℕ) ^ (K - i) *
        (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ i)).card :=
  LowAnnularWeightBridge0366.annular_prefix_le_proxy b i j K hij hjK

theorem annular_prefix_le_corrected_proxy (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (i j K : ℕ)
    (hij : i ≤ j) (hjK : j ≤ K) :
    (∑ t ∈ Finset.Ico i j, (2 : ℕ) ^ (K - (t + 1)) *
      (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ (t + 1))).card) ≤
      2 * ((∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ j)).filter
        (fun a => (4 : ℕ) ^ i < a),
        AssignedProxyWeightCCA8.proxyWeight ((2 : ℕ) ^ K) a) + (2 : ℕ) ^ K) :=
  LowAnnularWeightBridge0366.annular_prefix_le_corrected_proxy b code i j K hij hjK

theorem low_annular_proxy_mass_with_correction (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (m i j K : ℕ)
    (hij : i ≤ j) (hjK : j ≤ K)
    (lower : ∀ t, i ≤ t → t < j →
      (4 : ℕ) ^ t ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ t)) :
    (j - i) ^ 2 * (4 : ℕ) ^ K ≤
      16672 * m ^ 2 * j *
        ((∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ j)).filter
          (fun a => (4 : ℕ) ^ i < a),
          AssignedProxyWeightCCA8.proxyWeight ((2 : ℕ) ^ K) a) + (2 : ℕ) ^ K) ^ 2 :=
  LowAnnularProxyMass0366.low_annular_proxy_mass_with_correction
    b code m i j K hij hjK lower

theorem low_annular_proxy_mass (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (m i j K : ℕ)
    (hij : i ≤ j) (hjK : j ≤ K)
    (lower : ∀ t, i ≤ t → t < j →
      (4 : ℕ) ^ t ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ t))
    (hwide : 66688 * m ^ 2 * j ≤ (j - i) ^ 2) :
    (j - i) ^ 2 * (4 : ℕ) ^ K ≤
      66688 * m ^ 2 * j *
        (∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ j)).filter
          (fun a => (4 : ℕ) ^ i < a),
          AssignedProxyWeightCCA8.proxyWeight ((2 : ℕ) ^ K) a) ^ 2 :=
  LowAnnularProxyMass0366.low_annular_proxy_mass b code m i j K hij hjK lower hwide

end LowAnnularExpectedTypes0366
