import LateForwardWindow

/-!
Independent literal contracts for the actual late forward-window bounds.
Every premise uses the original endpoint code and every conclusion exposes
the finite filtered proxy sum. The anchor need not lie in the marked set.
Preserve session 0366's annular proof and all earlier attribution recorded
in LateForwardWindow. These contracts do not assert registered H2 or root.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ForwardExpectedTypesA0bd

theorem actual_late_forward_proxy_mass_upper
    (b : ℕ → ℕ) (code : Erdos1191.EndpointTriangle.Consistent b)
    (P : Finset ℕ) (m M J i a s D : ℕ)
    (hP : ∀ c ∈ P, Erdos1191.EndpointTriangle.Mark b c)
    (late : 2 * (J + 1) ≤ i + 1) (cutoff : (4 : ℕ) ^ i < a)
    (lower : ∀ k ≥ J,
      (4 : ℕ) ^ k ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ k))
    (upper : ∀ k ≥ J,
      Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ k) ≤ M * (4 : ℕ) ^ k) :
    i * (∑ c ∈ P.filter (fun c => a < c ∧ c ≤ (4 : ℕ) ^ s * a),
      AssignedProxyWeightCCA8.proxyWeight D c) ^ 2 ≤
      4 * (1067008 * m ^ 2 * M ^ 2 + 1) * (s + 1) ^ 2 * D ^ 2 :=
  LateForwardWindowA0bd.actual_late_forward_proxy_mass_upper
    b code P m M J i a s D hP late cutoff lower upper

theorem actual_late_forward_proxy_allowance
    (b : ℕ → ℕ) (code : Erdos1191.EndpointTriangle.Consistent b)
    (P : Finset ℕ) (m M J i a s D : ℕ)
    (hP : ∀ c ∈ P, Erdos1191.EndpointTriangle.Mark b c)
    (late : 2 * (J + 1) ≤ i + 1) (cutoff : (4 : ℕ) ^ i < a)
    (lower : ∀ k ≥ J,
      (4 : ℕ) ^ k ≤ m * Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ k))
    (upper : ∀ k ≥ J,
      Erdos1191.EndpointTriangle.value b ((4 : ℕ) ^ k) ≤ M * (4 : ℕ) ^ k) :
    (∑ c ∈ P.filter (fun c => a < c ∧ c ≤ (4 : ℕ) ^ s * a),
      AssignedProxyWeightCCA8.proxyWeight D c) ≤
      Nat.sqrt ((4 * (1067008 * m ^ 2 * M ^ 2 + 1) *
        (s + 1) ^ 2 * D ^ 2) / i) :=
  LateForwardWindowA0bd.actual_late_forward_proxy_allowance
    b code P m M J i a s D hP late cutoff lower upper

end ForwardExpectedTypesA0bd
