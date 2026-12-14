import lemmas.E1191Session026b.FixedWidthLowerMass

/-!
# Independent literal contracts for the finite fixed-width lower-mass helper

Session sess-20261214-0607-026b; claimed scope
fixed_width_low_annular_lower_mass_026b at
521460f935db30a6334e84364af75f96de42f757.

These contracts repeat the two exact claimed propositions using the original
endpoint code and proxy-mass definitions. They introduce no target alias,
desired-mass premise, positive-m premise, or isolation premise. The original
count, mean, finite-minimum, and annular-bridge credits remain with their authors.
This is only the finite helper interface, not a registered Erdos1191 root proof.
-/

set_option autoImplicit false

namespace ExpectedTypesFixedWidth026b

theorem low_annular_proxy_mass_from_upper_mean_exact
    (b : ℕ → ℕ) (code : Erdos1191.EndpointTriangle.Consistent b)
    (m M J i j K : ℕ) (hij : i ≤ j) (hjK : j ≤ K)
    (late : 2 * (J + 1) ≤ i)
    (lower : ∀ t ≥ J,
      (4 : ℕ) ^ t ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ t))
    (upper : Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ i) ≤ M * (4 : ℕ) ^ i)
    (hwide : 16672 * m ^ 2 * (1067008 * m ^ 2 * M ^ 2 + 1) * j ≤
      (j - i) ^ 2 * i) :
    (j - i) ^ 2 * (4 : ℕ) ^ K ≤
      66688 * m ^ 2 * j * (LowAnnularWeightBridge0366.proxyMass b i j K) ^ 2 :=
  E1191Session026b.FixedWidthLowerMass.low_annular_proxy_mass_from_upper_mean
    b code m M J i j K hij hjK late lower upper hwide

theorem low_annular_proxy_mass_fixed_width_exact
    (b : ℕ → ℕ) (code : Erdos1191.EndpointTriangle.Consistent b)
    (m M J i w K : ℕ) (hwi : w ≤ i) (hiwK : i + w ≤ K)
    (late : 2 * (J + 1) ≤ i)
    (lower : ∀ t ≥ J,
      (4 : ℕ) ^ t ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ t))
    (upper : Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ i) ≤ M * (4 : ℕ) ^ i)
    (hwide : 33344 * m ^ 2 * (1067008 * m ^ 2 * M ^ 2 + 1) ≤ w ^ 2) :
    w ^ 2 * (4 : ℕ) ^ K ≤
      66688 * m ^ 2 * (i + w) *
        (LowAnnularWeightBridge0366.proxyMass b i (i + w) K) ^ 2 :=
  E1191Session026b.FixedWidthLowerMass.low_annular_proxy_mass_fixed_width
    b code m M J i w K hwi hiwK late lower upper hwide

end ExpectedTypesFixedWidth026b
