import LowAnnulus
import LateAnnularCriterion

/-!
# Independent contracts for the localized Erdős 1191 criterion

Session sess-20261214-0607-026b. These types were written from the claimed
mathematical deliverables and the original endpoint-code interfaces. The
annulus is open on the left, the actual endpoint mass is used on the right,
and the late allowance and strict numerical premise are displayed literally.
No newly defined target alias replaces these original types.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ExpectedTypes026b

open Finset AssignedProxyWeightCCA8 AssignedHorizonMassCCA8
  AssignedHorizonConcentrationCCA8 SeparatedMixingC022 SeparatedHorizonCountC022

/-- Empty and nonempty endpoint annuli obey the same exact width bound. -/
theorem occupied_count (E : Finset (ℕ × ℕ)) (i j : ℕ)
    (hband : ∀ e ∈ E, 4 ^ i < e.2 ∧ e.2 ≤ 4 ^ j) :
    (occupied E).card ≤ j - i :=
  LowAnnulus026b.occupied_card_le_width E i j hband

/-- The actual original-gap separated mass has the localized charge. -/
theorem separated_concentration
    (b : ℕ → ℕ) (code : EndpointGapInvolution.Consistent b)
    (I P : Finset ℕ) (R : ℕ → Finset ℕ) (K A D i j p q U : ℕ)
    (hP : ∀ a ∈ P, EndpointGapInvolution.Mark b a)
    (hband : ∀ a ∈ P, 4 ^ i < a ∧ a ≤ 4 ^ j)
    (hmean : ∀ N ∈ occupied (separated I P R K A),
      AssignedHorizonMassCCA8.endpointMass b N ≤ U * N)
    (hp : p ≤ q * U) :
    q * mass I P R (proxyWeight D) K A ≤
      4 * D ^ 2 * (p * (j - i) +
        (q * U - p) * (goodHorizons b (separated I P R K A) p q).card) :=
  LowAnnulus026b.separated_annular_concentration code I P R K A D i j p q U
    hP hband hmean hp

/-- The conclusion concerns full endpoint means at exponents in `(i,j]`. -/
theorem original_endpoint_transfer
    (b : ℕ → ℕ) (code : Erdos1191.EndpointTriangle.Consistent b)
    (E : Finset (ℕ × ℕ)) (i j p q : ℕ)
    (hmarks : ∀ e ∈ E,
      Erdos1191.EndpointTriangle.Mark b e.1 ∧
      Erdos1191.EndpointTriangle.Mark b e.2 ∧ e.1 < e.2)
    (hband : ∀ e ∈ E, 4 ^ i < e.2 ∧ e.2 ≤ 4 ^ j) :
    (goodHorizons b E p q).card ≤
      ((Ioc i j).filter fun k =>
        p * 4 ^ k ≤ q * Erdos1191.EndpointTriangle.value b (4 ^ k)).card :=
  LateAnnularCriterion026b.restricted_to_annular_full b code E i j p q hmarks hband

/-- Literal full finite criterion: the forward allowance is derived from
the original eventual two-sided means, with no initial global cap. -/
theorem actual_late_annular_criterion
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
    (strict_budget :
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
      r ≤ ((Ioc i j).filter fun k =>
        p * 4 ^ k ≤ q * Erdos1191.EndpointTriangle.value b (4 ^ k)).card :=
  LateAnnularCriterion026b.actual_late_annular_good_horizons b code I P R B
    m M J i j H K D s p q r hH hHj hP hPb late hR hRb hfar hdis
    lower upper hp strict_budget

end ExpectedTypes026b
