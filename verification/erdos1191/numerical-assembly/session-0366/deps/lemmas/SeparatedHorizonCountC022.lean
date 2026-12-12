import lemmas.SeparatedMixingC022
import lemmas.AssignedHorizonConcentrationCCA8

/-!
# Good occupied horizons for separated low pairs

This is the finite count criterion proposed in the weighted-horizon notes of
session `sess-20261210-0036-cca8`, applied to the separated pairs from c022.
It uses W96, sessions 3727 and 6b31, e7c4, and the polarized argument of
session 9c42. Formalization by `sess-20261210-0111-c022`.

The hypotheses retain the endpoint-mean cap and strict scalar inequality.
No asymptotic estimate or resolution of the registered H2 is asserted.
-/

namespace SeparatedHorizonCountC022

open Finset EndpointGapInvolution AssignedProxyWeightCCA8
open AssignedHorizonMassCCA8 AssignedHorizonConcentrationCCA8 SeparatedMixingC022

/-- Occupied horizons where the assigned original gaps meet the threshold.
The threshold includes equality. -/
def goodHorizons (b : ℕ → ℕ) (E : Finset (ℕ × ℕ)) (p q : ℕ) : Finset ℕ :=
  good (occupied E) (restricted b E assignedHorizon) p q

/-- The assigned-horizon sum counts each participating separated low pair
once, independently of how many remote pairs witness participation. -/
theorem pairMass_separated (I P : Finset ℕ) (R : ℕ → Finset ℕ)
    (w : ℕ → ℕ) (K A : ℕ) :
    pairMass (separated I P R K A) w = mass I P R w K A := rfl

/-- At most the powers indexed by 0 through J can be occupied. -/
theorem occupied_card_le (E : Finset (ℕ × ℕ)) (J : ℕ)
    (hpos : ∀ x ∈ E, 0 < x.2) (hcap : ∀ x ∈ E, x.2 ≤ 4^J) :
    (occupied E).card ≤ J + 1 := by
  have hsub : occupied E ⊆ (range (J + 1)).image (fun j => (4 : ℕ)^j) := by
    intro N hN
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hN
    have hle := (horizon_index_le_and_dvd (hpos x hx) (hcap x hx)).1
    exact mem_image.mpr ⟨horizonIndex x.2, mem_range.mpr (Nat.lt_succ_of_le hle), rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (le_of_eq (card_range _)))

private theorem low_pair_mem {I P : Finset ℕ} {R : ℕ → Finset ℕ} {K A : ℕ}
    {x : ℕ × ℕ} (hx : x ∈ separated I P R K A) :
    x.1 ∈ P ∧ x.2 ∈ P ∧ x.1 < x.2 := by
  have hinc := (mem_filter.mp (mem_filter.mp hx).1).1
  obtain ⟨hprod, hlt⟩ := mem_filter.mp hinc
  obtain ⟨ha, hc⟩ := mem_product.mp hprod
  exact ⟨ha, hc, hlt⟩

/-- Concentration at the actual original-gap fibers of the separated pairs.
Only the full endpoint means at occupied horizons need an upper bound. -/
theorem separated_concentration {b : ℕ → ℕ} (code : Consistent b)
    (I P : Finset ℕ) (R : ℕ → Finset ℕ) (K A D J p q U : ℕ)
    (hP : ∀ a ∈ P, Mark b a) (hcap : ∀ a ∈ P, a ≤ 4^J)
    (hmean : ∀ N ∈ occupied (separated I P R K A), endpointMass b N ≤ U * N)
    (hp : p ≤ q * U) :
    q * mass I P R (proxyWeight D) K A ≤ 4 * D^2 *
      (p * (J + 1) + (q * U - p) * (goodHorizons b (separated I P R K A) p q).card) := by
  let E := separated I P R K A
  have hmarks : ∀ x ∈ E, Mark b x.1 ∧ Mark b x.2 ∧ x.1 < x.2 := by
    intro x hx
    obtain ⟨ha, hc, hlt⟩ := low_pair_mem hx
    exact ⟨hP _ ha, hP _ hc, hlt⟩
  have hE : ∀ x ∈ E, x.2 ≤ 4^J := fun x hx => hcap x.2 (low_pair_mem hx).2.1
  have hpos : ∀ x ∈ E, 0 < x.2 :=
    fun x hx => Nat.lt_of_le_of_lt (Nat.zero_le x.1) (hmarks x hx).2.2
  rw [← pairMass_separated]
  exact (assigned_four_power_concentration code E D J p q U hmarks hE hmean hp).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left p
      (occupied_card_le E J hpos hE)) _))

/-- Substitute the bound for the pair mass into the separated budget. The
factor 16 is the product of the two factors of four. -/
theorem scaled_budget_le {Q K n V L W F M q D C : ℕ}
    (hM : q * M ≤ 4 * D^2 * C) :
    q * budget Q K n V L W F M ≤ Q *
      (q * ((n + 2*K)*V + 2*(n+K)*K*L^2 + 4*K*(W*F)) + 16*K*D^2*C) := by
  rw [budget_eq]
  calc
    _ = Q * (q * ((n + 2*K)*V + 2*(n+K)*K*L^2 + 4*K*(W*F)) + 4*K*(q*M)) := by
      ring
    _ ≤ Q * (q * ((n + 2*K)*V + 2*(n+K)*K*L^2 + 4*K*(W*F)) +
        4*K*(4*D^2*C)) := Nat.mul_le_mul_left Q
          (Nat.add_le_add_left (Nat.mul_le_mul_left (4*K) hM) _)
    _ = _ := by ring

/-- A sufficient strict inequality in the finite statistics forces at least
r good occupied horizons. Here D scales the canonical proxies, L and F are
the pointwise and forward caps used in the separated budget, and Z is the
remote second moment in its application. The numerator and denominator of
the threshold are p and q. No division by q or by qU − p is used. -/
theorem force_good_horizons {b : ℕ → ℕ} (code : Consistent b)
    (I P : Finset ℕ) (R : ℕ → Finset ℕ)
    (K A D J p q U r Q n V L W F Z : ℕ)
    (hP : ∀ a ∈ P, Mark b a) (hcap : ∀ a ∈ P, a ≤ 4^J)
    (hmean : ∀ N ∈ occupied (separated I P R K A), endpointMass b N ≤ U * N)
    (hp : p ≤ q * U)
    (hbudget : W^2 * Z ≤ budget Q K n V L W F (mass I P R (proxyWeight D) K A))
    (hslack : Q * (q * ((n + 2*K)*V + 2*(n+K)*K*L^2 + 4*K*(W*F)) +
      16*K*D^2*(p*(J+1) + (q*U-p)*(r-1))) < q * (W^2 * Z)) :
    r ≤ (goodHorizons b (separated I P R K A) p q).card := by
  apply Nat.le_of_not_gt
  intro hlt
  have hcount : (goodHorizons b (separated I P R K A) p q).card ≤ r - 1 := by
    omega
  have hm := separated_concentration code I P R K A D J p q U hP hcap hmean hp
  have hM : q * mass I P R (proxyWeight D) K A ≤ 4 * D^2 *
      (p * (J + 1) + (q * U - p) * (r - 1)) := hm.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcount) _))
  exact (Nat.not_le_of_gt hslack) ((Nat.mul_le_mul_left q hbudget).trans
    (scaled_budget_le hM))

end SeparatedHorizonCountC022

#print axioms SeparatedHorizonCountC022.pairMass_separated
#print axioms SeparatedHorizonCountC022.occupied_card_le
#print axioms SeparatedHorizonCountC022.separated_concentration
#print axioms SeparatedHorizonCountC022.scaled_budget_le
#print axioms SeparatedHorizonCountC022.force_good_horizons
