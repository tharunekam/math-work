import lemmas.SunBaseNineSourcePrimes

/-! The first lift at each source of the base-nine forest. The covering already
certifies the mod-`q` power congruence; its quotient is the unit cofactor. -/
namespace SunBaseNine
open SunBaseNineCover

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem row_shapes : ∀ r ∈ rows, r.period < r.prime ∧
    (r.prime = 11 → r.period = 5 ∧ r.residue = 4) := by decide

theorem source_period_lt {r : Row} (hr : r ∈ rows) : r.period < r.prime :=
  (row_shapes r hr).1

theorem stationary_source {r : Row} (hr : r ∈ rows) (h : r.prime = 11) :
    r.period = 5 ∧ r.residue = 4 := (row_shapes r hr).2 h

theorem source_valuation {r : Row} (hr : r ∈ rows) (h : r.prime ≠ 11) :
    ∃ u, r.prime.Coprime u ∧ 9^r.period = 1 + r.prime*u := by
  let u := 9^r.period / r.prime
  have prime := SunBaseNinePratt.source_prime_by_divisors hr
  have hit := (source_data r hr).2.2.2.2.2.1
  have no := (source_data r hr).2.2.2.2.2.2.1
  rw [if_neg h] at no
  have shape : 9^r.period = 1+r.prime*u := by
    simpa only [hit] using (Nat.mod_add_div (9^r.period) r.prime).symm
  refine ⟨u,?_,shape⟩
  rcases prime.2 (r.prime.gcd u) (Nat.gcd_dvd_left ..) with one | all_
  · exact one
  · have dvd := Nat.gcd_dvd_right r.prime u
    rw [all_] at dvd
    obtain ⟨v,hv⟩ := dvd
    have sqdiv : r.prime^2 ∣ r.prime*u := ⟨v,by rw [hv,Nat.pow_two,Nat.mul_assoc]⟩
    have hp2 : 1 < r.prime^2 := Nat.one_lt_pow (by decide) prime.1
    apply False.elim
    apply no
    rw [shape,Nat.add_mod,Nat.mod_eq_zero_of_dvd sqdiv,Nat.add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt hp2]

theorem source_target_ne {r : Row} (hr : r ∈ rows) :
    (62500 + 9^r.residue) % r.prime ≠ (1 + 3125^2) % r.prime :=
  (source_data r hr).2.2.2.2.2.2.2.1

end SunBaseNine

#print axioms SunBaseNine.source_valuation
#print axioms SunBaseNine.source_period_lt
#print axioms SunBaseNine.stationary_source
#print axioms SunBaseNine.source_target_ne
