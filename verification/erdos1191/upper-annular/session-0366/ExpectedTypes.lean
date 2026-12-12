import AnnularUpperMass0366

/-!
Independent expanded contracts for the actual variable-width annular upper mass.
All mean premises use the original endpoint code. The shell and annulus
retain open left and closed right endpoints. The proxy scale D is arbitrary;
no critical-profile or desired mass estimate is an input.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace UpperAnnularExpected0366

theorem shell_mass_sq_le_count (b : ℕ → ℕ) (t D : ℕ) :
    (4 : ℕ) ^ t *
      (∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ (t + 1))).filter
        (fun a => (4 : ℕ) ^ t < a), AssignedProxyWeightCCA8.proxyWeight D a) ^ 2 ≤
      (Erdos1191.EndpointScale.count b (t + 1)) ^ 2 * D ^ 2 :=
  AnnularUpperShell0366.shell_mass_sq_le_count b t D

theorem shell_mass_upper (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b) (m M J t D : ℕ)
    (late : 2 * (J + 1) ≤ t + 1)
    (lower : ∀ k ≥ J,
      (4 : ℕ) ^ k ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ k))
    (upper : ∀ k ≥ J,
      Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ k) ≤ M * (4 : ℕ) ^ k) :
    (t + 1) *
      (∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ (t + 1))).filter
        (fun a => (4 : ℕ) ^ t < a), AssignedProxyWeightCCA8.proxyWeight D a) ^ 2 ≤
      4 * (1067008 * m ^ 2 * M ^ 2 + 1) * D ^ 2 :=
  AnnularUpperShell0366.shell_mass_upper b code m M J t D late lower upper

theorem annular_sum_eq_sum_shells (b : ℕ → ℕ) (f : ℕ → ℕ)
    (i j : ℕ) (hij : i ≤ j) :
    (∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ j)).filter
      (fun a => (4 : ℕ) ^ i < a), f a) =
      ∑ t ∈ Finset.Ico i j,
        ∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ (t + 1))).filter
          (fun a => (4 : ℕ) ^ t < a), f a :=
  AnnularUpperMass0366.annular_sum_eq_sum_shells b f i j hij

theorem actual_annular_proxy_mass_upper (b : ℕ → ℕ)
    (code : Erdos1191.EndpointTriangle.Consistent b)
    (m M J i j D : ℕ) (hij : i ≤ j)
    (late : 2 * (J + 1) ≤ i + 1)
    (lower : ∀ k ≥ J,
      (4 : ℕ) ^ k ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ k))
    (upper : ∀ k ≥ J,
      Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ k) ≤ M * (4 : ℕ) ^ k) :
    i * (∑ a ∈ (Erdos1191.EndpointTriangle.markPrefix b ((4 : ℕ) ^ j)).filter
      (fun a => (4 : ℕ) ^ i < a), AssignedProxyWeightCCA8.proxyWeight D a) ^ 2 ≤
      4 * (1067008 * m ^ 2 * M ^ 2 + 1) * (j - i) ^ 2 * D ^ 2 :=
  AnnularUpperMass0366.actual_annular_proxy_mass_upper b code m M J i j D hij late lower upper

end UpperAnnularExpected0366
