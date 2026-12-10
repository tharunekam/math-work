import lemmas.AssignedHorizonMassCCA8

/-!
# Concentration on occupied horizons of original gaps

This finite counting step follows equation (43) in the weighted mixed-gap
argument of session `sess-20261209-1418-polarized-9c42`. It uses the endpoint
criterion of W96, session 3727's consistency interface, session 6b31's
endpoint-weight framework, and the mixed-incidence work of e7c4 and c022.
The finite mass transfer is from session `sess-20261210-0036-cca8`.

The sharper estimate only charges the threshold to horizons that fail it.
A lower input for the pair weight is still required to force many good
horizons. No analytic estimate or resolution of the open H2 is asserted.
Formalization: sess-20261210-0036-cca8.
-/

namespace AssignedHorizonConcentrationCCA8

open Finset EndpointGapInvolution AssignedHorizonMassCCA8

/-- Horizons where the restricted mass meets the threshold, including equality. -/
def good (T : Finset ℕ) (B : ℕ → ℕ) (p q : ℕ) : Finset ℕ :=
  T.filter fun N => p * N ≤ q * B N

/-- The complementary horizons inside the same finite set. -/
def bad (T : Finset ℕ) (B : ℕ → ℕ) (p q : ℕ) : Finset ℕ :=
  T.filter fun N => ¬ p * N ≤ q * B N

private theorem group_bound (S : Finset ℕ) (B : ℕ → ℕ) (C q V : ℕ)
    (hden : ∀ N ∈ S, N ∣ C) (hbound : ∀ N ∈ S, q * B N ≤ V * N) :
    q * (∑ N ∈ S, (C / N) * B N) ≤ C * (V * S.card) := by
  rw [mul_sum]
  calc
    _ ≤ ∑ _N ∈ S, C * V := by
      apply sum_le_sum
      intro N hN
      calc
        q * ((C / N) * B N) = (C / N) * (q * B N) := Nat.mul_left_comm _ _ _
        _ ≤ (C / N) * (V * N) := Nat.mul_le_mul_left _ (hbound N hN)
        _ = C * V := by
          rw [Nat.mul_left_comm, Nat.div_mul_cancel (hden N hN), Nat.mul_comm]
    _ = C * (V * S.card) := by
      rw [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm S.card, Nat.mul_assoc]

/-- A uniform upper bound on the means and the exact threshold partition
control the entire normalized sum after clearing the horizon denominators. -/
theorem cleared_mean_split (T : Finset ℕ) (B : ℕ → ℕ) (C p q U : ℕ)
    (hden : ∀ N ∈ T, N ∣ C) (hmean : ∀ N ∈ T, B N ≤ U * N) :
    q * (∑ N ∈ T, (C / N) * B N) ≤
      C * (p * (bad T B p q).card + q * U * (good T B p q).card) := by
  have partition :
      (∑ N ∈ bad T B p q, (C / N) * B N) +
      (∑ N ∈ good T B p q, (C / N) * B N) =
      ∑ N ∈ T, (C / N) * B N :=
    sum_filter_not_add_sum_filter T (fun N => p * N ≤ q * B N)
      (fun N => (C / N) * B N)
  rw [← partition, Nat.mul_add, Nat.mul_add C]
  apply Nat.add_le_add
  · apply group_bound (bad T B p q) B C q p
    · exact fun N hN => hden N (mem_filter.mp hN).1
    · exact fun _ hN => Nat.le_of_not_ge (mem_filter.mp hN).2
  · apply group_bound (good T B p q) B C q (q * U)
    · exact fun N hN => hden N (mem_filter.mp hN).1
    · intro N hN
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left q (hmean N (mem_filter.mp hN).1)

/-- Apply the cleared mean split to any finite mass transfer (B). Positivity
of the common denominator permits cancellation. -/
theorem transfer_concentration (T : Finset ℕ) (B : ℕ → ℕ) (C P D p q U : ℕ)
    (hC : 0 < C) (hden : ∀ N ∈ T, N ∣ C)
    (hmean : ∀ N ∈ T, B N ≤ U * N)
    (htransfer : C * P ≤ 4 * D^2 * ∑ N ∈ T, (C / N) * B N) :
    q * P ≤ 4 * D^2 *
      (p * (bad T B p q).card + q * U * (good T B p q).card) := by
  apply (Nat.mul_le_mul_left_iff hC).mp
  calc
    C * (q * P) = q * (C * P) := Nat.mul_left_comm _ _ _
    _ ≤ q * (4 * D^2 * ∑ N ∈ T, (C / N) * B N) :=
      Nat.mul_le_mul_left q htransfer
    _ = 4 * D^2 * (q * ∑ N ∈ T, (C / N) * B N) := Nat.mul_left_comm _ _ _
    _ ≤ 4 * D^2 * (C *
        (p * (bad T B p q).card + q * U * (good T B p q).card)) :=
      Nat.mul_le_mul_left _ (cleared_mean_split T B C p q U hden hmean)
    _ = _ := Nat.mul_left_comm _ _ _

/-- Replacing the number of bad horizons by the exact complementary count
leaves only the excess of the good-horizon cap above the threshold. -/
theorem bad_good_rewrite (T : Finset ℕ) (B : ℕ → ℕ) (p q U : ℕ)
    (hp : p ≤ q * U) :
    p * (bad T B p q).card + q * U * (good T B p q).card =
      p * T.card + (q * U - p) * (good T B p q).card := by
  have count : (good T B p q).card + (bad T B p q).card = T.card :=
    card_filter_add_card_filter_not (s := T) (fun N => p * N ≤ q * B N)
  have split : p * (good T B p q).card +
      (q * U - p) * (good T B p q).card = q * U * (good T B p q).card := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hp]
  rw [← count, Nat.mul_add, ← split]
  omega

/-- Restricted mass at the original gap labels whose upper endpoints were
assigned to this horizon. -/
def restricted (b : ℕ → ℕ) (E : Finset (ℕ × ℕ)) (h : ℕ → ℕ) (N : ℕ) : ℕ :=
  gapMass b (fiber E h N) N

/-- The actual finite proxy transfer gives concentration on the selected
horizons when their restricted endpoint means are uniformly bounded. -/
theorem assigned_proxy_concentration {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ)) (w h : ℕ → ℕ) (T : Finset ℕ) (D C p q U : ℕ)
    (hmarks : ∀ r ∈ E, Mark b r.1 ∧ Mark b r.2 ∧ r.1 < r.2)
    (horizon : ∀ r ∈ E, r.2 ≤ h r.2 ∧ h r.2 < 4 * r.2)
    (hweight : ∀ r ∈ E,
      r.1 * (w r.1)^2 ≤ D^2 ∧ r.2 * (w r.2)^2 ≤ D^2)
    (hcover : ∀ r ∈ E, h r.2 ∈ T)
    (hC : 0 < C) (hden : ∀ N ∈ T, N ∣ C)
    (hmean : ∀ N ∈ T, restricted b E h N ≤ U * N) :
    q * pairMass E w ≤ 4 * D^2 *
      (p * (bad T (restricted b E h) p q).card +
       q * U * (good T (restricted b E h) p q).card) := by
  exact transfer_concentration T (restricted b E h) C (pairMass E w) D p q U
    hC hden hmean
    (assigned_proxy_horizon_sum code E w h T D C hmarks horizon hweight hcover hden)

/-- The distinct powers of four occupied by the upper marks of the pairs. -/
def occupied (E : Finset (ℕ × ℕ)) : Finset ℕ :=
  E.image fun r => assignedHorizon r.2

/-- For the canonical proxies, a bound on the full endpoint sum suffices.
All horizon choices and the common denominator come from the upper cap. -/
theorem assigned_four_power_concentration {b : ℕ → ℕ} (code : Consistent b)
    (E : Finset (ℕ × ℕ)) (D J p q U : ℕ)
    (hmarks : ∀ r ∈ E, Mark b r.1 ∧ Mark b r.2 ∧ r.1 < r.2)
    (hcap : ∀ r ∈ E, r.2 ≤ 4^J)
    (hmean : ∀ N ∈ occupied E, endpointMass b N ≤ U * N)
    (hp : p ≤ q * U) :
    q * pairMass E (AssignedProxyWeightCCA8.proxyWeight D) ≤ 4 * D^2 *
      (p * (occupied E).card +
        (q * U - p) * (good (occupied E) (restricted b E assignedHorizon) p q).card) := by
  have hpos (r : ℕ × ℕ) (hr : r ∈ E) : 0 < r.2 :=
    Nat.lt_of_le_of_lt (Nat.zero_le r.1) (hmarks r hr).2.2
  have hden : ∀ N ∈ occupied E, N ∣ 4^J := by
    intro N hN
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hN
    exact (AssignedProxyWeightCCA8.horizon_index_le_and_dvd
      (hpos r hr) (hcap r hr)).2
  have hbound : ∀ N ∈ occupied E, restricted b E assignedHorizon N ≤ U * N := by
    intro N hN
    apply Nat.le_trans _ (hmean N hN)
    apply gapMass_le_endpointMass code (fiber E assignedHorizon N) N
    · exact fun r hr => hmarks r (mem_filter.mp hr).1
    · intro r hr
      obtain ⟨he, heq⟩ := mem_filter.mp hr
      rw [← heq]
      exact (AssignedProxyWeightCCA8.horizon_index_bounds r.2 (hpos r he)).1
  rw [← bad_good_rewrite (occupied E) (restricted b E assignedHorizon) p q U hp]
  exact transfer_concentration (occupied E) (restricted b E assignedHorizon) (4^J)
    (pairMass E (AssignedProxyWeightCCA8.proxyWeight D)) D p q U
    (Nat.pow_pos (by decide : 0 < 4)) hden hbound
    (assigned_four_power_mass code E D J hmarks hcap)

end AssignedHorizonConcentrationCCA8
