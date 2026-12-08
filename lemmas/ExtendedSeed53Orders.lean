prelude
import ExtendedSeed53OrderData
import DyadicSeedPeriodLaw
import Level18OddCofactor

/-! Exact orders and all negative-half-period exponents in the original level-18 table. -/
namespace ExtendedSeed53Orders

private theorem criteria {d q : Nat} (row : (d,q) ∈ ExtendedSeed53.seeds) (e : Nat) :
    (53^e % q = 1 ↔ 524288*d ∣ e) ∧ (q ∣ 53^e+1 ↔ e % (524288*d) = 262144*d) := by
  obtain ⟨⟨hd,hq⟩,period,proper⟩ := ExtendedSeed53OrderData.order_data row
  have half : 53^(262144*d) % q + 1 = q :=
    (DyadicSeedPeriodLaw.plus_one_iff_residue (Nat.lt_trans (by decide) hq)).mp
      (ExtendedSeed53.seed_dvd row)
  exact ⟨DyadicSeedPeriodLaw.full_order (a:=53) (k:=18) hd hq period half proper e,
    DyadicSeedPeriodLaw.negative_residue (a:=53) (k:=18) hd hq period half proper e⟩

theorem full_order {d q : Nat} (row : (d,q) ∈ ExtendedSeed53.seeds) (e : Nat) :
    53^e % q = 1 ↔ 524288*d ∣ e := (criteria row e).1

theorem seed_iff_exponent {d q : Nat} (row : (d,q) ∈ ExtendedSeed53.seeds) (e : Nat) :
    q ∣ 53^e+1 ↔ e % (524288*d) = 262144*d := (criteria row e).2

theorem seed_iff_dvd_cofactor {d q : Nat} (row : (d,q) ∈ ExtendedSeed53.seeds)
    (t : Nat) (odd : t % 2 = 1) : q ∣ 53^(262144*t)+1 ↔ d ∣ t := by
  rw [seed_iff_exponent row, show 524288*d = 262144*(2*d) by omega]
  exact Level18OddCofactor.half_period_iff (by decide) odd

end ExtendedSeed53Orders
