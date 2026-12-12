import lemmas.AssignedProxyWeightCCA8
import lemmas.WeightedSidonBridgeC022
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Assigned-horizon mass of distinct original gaps

Finite summation of the endpoint-weight bridge in equations (42)--(43) of
session `sess-20261209-1418-polarized-9c42`, following W96, session 3727,
session 6b31 and the mixed-incidence work of e7c4. The consistency-to-gap
injectivity theorem is reused from session c022, and the scalar proxy-weight
bound is the companion module of session `sess-20261210-0036-cca8`.

The domains here consist of original increasing marked pairs. Their original
positive differences are counted once, using the unchanged `Consistent` and
`Mark` predicates. This module makes no long-output transport claim and does
not supply the analytic lower bound or settle the open bounded-means H2.
Formalization: sess-20261210-0036-cca8.
-/

namespace AssignedHorizonMassCCA8

open Finset EndpointGapInvolution

/-- The original positive difference of an increasing pair. -/
def gap (p : ℕ × ℕ) : ℕ := p.2 - p.1

/-- Each represented original difference occurs once in this finite image. -/
def gapLabels (E : Finset (ℕ × ℕ)) : Finset ℕ := E.image gap

/-- Natural proxy product weight of a finite set of pairs. -/
def pairMass (E : Finset (ℕ × ℕ)) (w : ℕ → ℕ) : ℕ :=
  ∑ p ∈ E, w p.1 * w p.2

/-- Actual endpoint mass restricted to the original gap image. -/
def gapMass (b : ℕ → ℕ) (E : Finset (ℕ × ℕ)) (N : ℕ) : ℕ :=
  ∑ d ∈ gapLabels E, Nat.sqrt (N / b d)

/-- The full positive-label endpoint sum at horizon `N`. Natural division by
zero makes absent labels contribute zero. -/
def endpointMass (b : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 N, Nat.sqrt (N / b d)

private theorem mark_pos {b : ℕ → ℕ} {a : ℕ} (ha : Mark b a) : 0 < a := by
  obtain ⟨i, hi, hbi, hmark⟩ := ha
  rcases hmark with rfl | rfl <;> omega

/-- Consistency recovers both endpoints, so no gap multiplicity is assumed. -/
theorem gap_injective {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ))
    (hmarks : ∀ p ∈ E, Mark b p.1 ∧ Mark b p.2 ∧ p.1 < p.2) :
    Set.InjOn gap (E : Set (ℕ × ℕ)) := by
  intro p hp q hq heq
  obtain ⟨ha, hy, hay⟩ := hmarks p hp
  obtain ⟨hc, hz, hcz⟩ := hmarks q hq
  have endpoints := WeightedSidonBridgeC022.marked_gap_endpoints
    code ha hy hc hz hay hcz heq
  exact Prod.ext endpoints.1 endpoints.2

/-- Every gap in the image is an actual represented positive label in the
endpoint-sum range. -/
theorem gapLabels_spec {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ)) (N : ℕ)
    (hmarks : ∀ p ∈ E, Mark b p.1 ∧ Mark b p.2 ∧ p.1 < p.2)
    (hcap : ∀ p ∈ E, p.2 ≤ N) :
    gapLabels E ⊆ Icc 1 N ∧ ∀ d ∈ gapLabels E, 0 < b d := by
  constructor
  · intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    have hpord := (hmarks p hp).2.2
    have hpcap := hcap p hp
    apply mem_Icc.mpr
    dsimp [gap]
    omega
  · intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    obtain ⟨ha, hy, hay⟩ := hmarks p hp
    change 0 < b (p.2 - p.1)
    rw [difference code ha hy hay]
    exact mark_pos ha

/-- Exact reindexing through original positive labels, with injectivity proved
from the marked-endpoint consistency premise. -/
theorem gapMass_eq_pair_sum {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ)) (N : ℕ)
    (hmarks : ∀ p ∈ E, Mark b p.1 ∧ Mark b p.2 ∧ p.1 < p.2) :
    gapMass b E N = ∑ p ∈ E, Nat.sqrt (N / b (gap p)) := by
  exact sum_image (gap_injective code E hmarks)

/-- The restricted image sum is bounded by the actual full endpoint sum. -/
theorem gapMass_le_endpointMass {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ)) (N : ℕ)
    (hmarks : ∀ p ∈ E, Mark b p.1 ∧ Mark b p.2 ∧ p.1 < p.2)
    (hcap : ∀ p ∈ E, p.2 ≤ N) :
    gapMass b E N ≤ endpointMass b N := by
  exact sum_le_sum_of_subset (gapLabels_spec code E N hmarks hcap).1

/-- Finite original-gap transfer (A). Natural proxy weights are converted to
actual endpoint weights at an assigned horizon; every gap is counted once. -/
theorem assigned_proxy_gap_sum {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ)) (w : ℕ → ℕ) (D N : ℕ)
    (hmarks : ∀ p ∈ E, Mark b p.1 ∧ Mark b p.2 ∧ p.1 < p.2)
    (horizon : ∀ p ∈ E, p.2 ≤ N ∧ N < 4 * p.2)
    (hweight : ∀ p ∈ E,
      p.1 * (w p.1)^2 ≤ D^2 ∧ p.2 * (w p.2)^2 ≤ D^2) :
    N * pairMass E w ≤ 4 * D^2 * gapMass b E N := by
  rw [gapMass_eq_pair_sum code E N hmarks]
  simp only [pairMass, mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨ha, hy, hay⟩ := hmarks p hp
  obtain ⟨hyN, hNy⟩ := horizon p hp
  obtain ⟨hu, hv⟩ := hweight p hp
  simpa only [gap, Nat.mul_assoc] using
    (AssignedProxyWeightCCA8.consistent_gap_proxy_weight
      code ha hy hay hyN hNy hu hv).2.2.2

/-- The same transfer with the full endpoint sum on its right-hand side. -/
theorem assigned_proxy_endpoint_sum {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ)) (w : ℕ → ℕ) (D N : ℕ)
    (hmarks : ∀ p ∈ E, Mark b p.1 ∧ Mark b p.2 ∧ p.1 < p.2)
    (horizon : ∀ p ∈ E, p.2 ≤ N ∧ N < 4 * p.2)
    (hweight : ∀ p ∈ E,
      p.1 * (w p.1)^2 ≤ D^2 ∧ p.2 * (w p.2)^2 ≤ D^2) :
    N * pairMass E w ≤ 4 * D^2 * endpointMass b N := by
  exact (assigned_proxy_gap_sum code E w D N hmarks horizon hweight).trans
    (Nat.mul_le_mul_left _ (gapMass_le_endpointMass code E N hmarks
      (fun p hp => (horizon p hp).1)))

/-- A fiber consists of precisely the pairs assigned to a given horizon by
their upper mark. No injectivity or monotonicity of the assignment is needed. -/
def fiber (E : Finset (ℕ × ℕ)) (h : ℕ → ℕ) (N : ℕ) : Finset (ℕ × ℕ) :=
  E.filter fun p => h p.2 = N

/-- Exact partition of the original pair weight by assigned horizon. -/
theorem pairMass_fiberwise (E : Finset (ℕ × ℕ)) (w h : ℕ → ℕ) (T : Finset ℕ)
    (hcover : ∀ p ∈ E, h p.2 ∈ T) :
    (∑ N ∈ T, pairMass (fiber E h N) w) = pairMass E w := by
  exact sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => h p.2)
    hcover (fun p => w p.1 * w p.2)

/-- The normalized finite horizon transfer (B), with denominators cleared.
Take any common multiple `C` of the horizons, for example their product.
For positive horizons and positive `C, D`, division by `4 * D^2 * C` gives
the exact rational inequality with no floor loss in `C / N`. -/
theorem assigned_proxy_horizon_sum {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ)) (w h : ℕ → ℕ) (T : Finset ℕ) (D C : ℕ)
    (hmarks : ∀ p ∈ E, Mark b p.1 ∧ Mark b p.2 ∧ p.1 < p.2)
    (horizon : ∀ p ∈ E, p.2 ≤ h p.2 ∧ h p.2 < 4 * p.2)
    (hweight : ∀ p ∈ E,
      p.1 * (w p.1)^2 ≤ D^2 ∧ p.2 * (w p.2)^2 ≤ D^2)
    (hcover : ∀ p ∈ E, h p.2 ∈ T)
    (hden : ∀ N ∈ T, N ∣ C) :
    C * pairMass E w ≤
      4 * D^2 * ∑ N ∈ T, (C / N) * gapMass b (fiber E h N) N := by
  rw [← pairMass_fiberwise E w h T hcover, mul_sum, mul_sum]
  apply sum_le_sum
  intro N hN
  have hf : ∀ p ∈ fiber E h N, p.2 ≤ N ∧ N < 4 * p.2 := by
    intro p hp
    obtain ⟨he, heq⟩ := mem_filter.mp hp
    rw [← heq]
    exact horizon p he
  have bound := assigned_proxy_gap_sum code (fiber E h N) w D N
    (fun p hp => hmarks p (mem_filter.mp hp).1) hf
    (fun p hp => hweight p (mem_filter.mp hp).1)
  calc
    C * pairMass (fiber E h N) w =
        (C / N) * (N * pairMass (fiber E h N) w) := by
      rw [← Nat.mul_assoc, Nat.div_mul_cancel (hden N hN)]
    _ ≤ (C / N) * (4 * D^2 * gapMass b (fiber E h N) N) :=
      Nat.mul_le_mul_left _ bound
    _ = 4 * D^2 * ((C / N) * gapMass b (fiber E h N) N) :=
      Nat.mul_left_comm _ _ _

/-- The constructive square-root proxies satisfy the horizon transfer with
no separate weight assumptions. -/
theorem assigned_sqrt_proxy_horizon_sum {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ)) (h : ℕ → ℕ) (T : Finset ℕ) (D C : ℕ)
    (hmarks : ∀ p ∈ E, Mark b p.1 ∧ Mark b p.2 ∧ p.1 < p.2)
    (horizon : ∀ p ∈ E, p.2 ≤ h p.2 ∧ h p.2 < 4 * p.2)
    (hcover : ∀ p ∈ E, h p.2 ∈ T)
    (hden : ∀ N ∈ T, N ∣ C) :
    C * pairMass E (AssignedProxyWeightCCA8.proxyWeight D) ≤
      4 * D^2 * ∑ N ∈ T, (C / N) * gapMass b (fiber E h N) N :=
  assigned_proxy_horizon_sum code E (AssignedProxyWeightCCA8.proxyWeight D)
    h T D C hmarks horizon
    (fun p _ => ⟨AssignedProxyWeightCCA8.proxy_weight_upper D p.1,
      AssignedProxyWeightCCA8.proxy_weight_upper D p.2⟩) hcover hden

/-- The canonical horizon is the least power of four reaching an upper mark. -/
def assignedHorizon (y : ℕ) : ℕ := 4 ^ AssignedProxyWeightCCA8.horizonIndex y

/-- Specialization to the constructive proxies, the canonical power-of-four
assignment, exactly the occupied horizons and the common denominator `4^J`.
The selection of original marked pairs is arbitrary within the upper cap. -/
theorem assigned_four_power_mass {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ)) (D J : ℕ)
    (hmarks : ∀ p ∈ E, Mark b p.1 ∧ Mark b p.2 ∧ p.1 < p.2)
    (hcap : ∀ p ∈ E, p.2 ≤ 4^J) :
    4^J * pairMass E (AssignedProxyWeightCCA8.proxyWeight D) ≤
      4 * D^2 * ∑ N ∈ E.image (fun p => assignedHorizon p.2),
        (4^J / N) * gapMass b (fiber E assignedHorizon N) N := by
  apply assigned_sqrt_proxy_horizon_sum code E assignedHorizon
    (E.image fun p => assignedHorizon p.2) D (4^J) hmarks
  · intro p hp
    exact AssignedProxyWeightCCA8.horizon_index_bounds p.2
      (mark_pos (hmarks p hp).2.1)
  · intro p hp
    exact mem_image_of_mem (fun q : ℕ × ℕ => assignedHorizon q.2) hp
  · intro N hN
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hN
    exact (AssignedProxyWeightCCA8.horizon_index_le_and_dvd
      (mark_pos (hmarks p hp).2.1) (hcap p hp)).2

end AssignedHorizonMassCCA8

