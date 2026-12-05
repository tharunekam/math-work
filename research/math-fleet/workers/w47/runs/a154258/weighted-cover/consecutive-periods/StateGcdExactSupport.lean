import FibonacciStateGCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.Basic

namespace A154258.StateGCD

/-- Every divisor of a return time gives a divisibility relation between the two state gcds. -/
theorem stateGcd_dvd_of_index_dvd {d e : ℕ} (h : d ∣ e) : stateGcd d ∣ stateGcd e := by
  let m := stateGcd d
  have hit : state m d = state m 0 := (state_return_iff m d).mpr (dvd_refl m)
  obtain ⟨k, rfl⟩ := h
  apply (state_return_iff m (d*k)).mp
  rw [← advance_eq_state m (d*k)]
  exact advance_multiple (step m) (state m 0) d ((advance_eq_state m d).trans hit) k

/-- The state gcd is a strong divisibility sequence, including at zero.
A common modulus has a positive least return as soon as one given return is positive. -/
theorem stateGcd_gcd (d e : ℕ) :
    stateGcd (d.gcd e) = (stateGcd d).gcd (stateGcd e) := by
  apply Nat.gcd_greatest (stateGcd_dvd_of_index_dvd (Nat.gcd_dvd_left d e))
    (stateGcd_dvd_of_index_dvd (Nat.gcd_dvd_right d e))
  intro m hd he
  by_cases hz : d = 0
  · simpa [hz] using he
  have witness : ∃ j : ℕ, 0 < j ∧ state m j = state m 0 :=
    ⟨d, Nat.pos_of_ne_zero hz, (state_return_iff m d).mpr hd⟩
  let t := Nat.find witness
  have least : LeastStatePeriod m t := by
    refine ⟨(Nat.find_spec witness).1, (Nat.find_spec witness).2, ?_⟩
    intro j hj hlt hret
    exact Nat.find_min witness hlt ⟨hj, hret⟩
  exact (period_dvd_iff_stateGcd least _).mp
    (Nat.dvd_gcd ((period_dvd_iff_stateGcd least d).mpr hd)
      ((period_dvd_iff_stateGcd least e).mpr he))

/-- A true period divides 6d precisely when its normalized period divides d. -/
theorem normalized_dvd_iff {t d : ℕ} : t / t.gcd 6 ∣ d ↔ t ∣ 6*d := by
  have hl : Nat.lcm 6 t = 6 * (t / t.gcd 6) := by
    rw [Nat.lcm_eq_mul_div, Nat.mul_div_assoc _ (Nat.gcd_dvd_right 6 t), Nat.gcd_comm 6 t]
  constructor
  · intro h
    have hm : Nat.lcm 6 t ∣ 6*d := by
      rw [hl]
      exact Nat.mul_dvd_mul_left 6 h
    exact (Nat.dvd_lcm_right 6 t).trans hm
  · intro h
    have hm := Nat.lcm_dvd (Nat.dvd_mul_right 6 d) h
    rw [hl, Nat.mul_dvd_mul_iff_left (by decide : 0 < 6)] at hm
    exact hm

theorem normalized_period_support {p t d : ℕ} (per : LeastStatePeriod p t) :
    p ∣ stateGcd (6*d) ↔ t / t.gcd 6 ∣ d :=
  (period_dvd_iff_stateGcd per _).symm.trans normalized_dvd_iff.symm

/-- Strip every prime dividing y from the positive integer x, with its full valuation. -/
def stripSupport (x y : ℕ) : ℕ := x / x.gcd (y^x)

theorem prime_dvd_stripSupport_iff {x y p : ℕ} (hx : 0 < x) (hp : p.Prime) :
    p ∣ stripSupport x y ↔ p ∣ x ∧ ¬p ∣ y := by
  let g := x.gcd (y^x)
  change p ∣ x/g ↔ _
  have hg : g ∣ x := Nat.gcd_dvd_left _ _
  have hy : g ∣ y^x := Nat.gcd_dvd_right _ _
  have identity : g*(x/g) = x := Nat.mul_div_cancel' hg
  constructor
  · intro h
    have px : p ∣ x := by
      rw [← identity]
      exact dvd_mul_of_dvd_right h g
    refine ⟨px, ?_⟩
    rintro ⟨z, hz⟩
    let v := x.factorization p
    have vle : v ≤ x := by
      calc
        v ≤ p*v := Nat.le_mul_of_pos_left _ hp.pos
        _ ≤ x := Nat.mul_factorization_le
    have hpow : p^v ∣ y^x := by
      rw [hz, mul_pow]
      exact (pow_dvd_pow p vle).trans (dvd_mul_right _ _)
    have hvg : p^v ∣ g := Nat.dvd_gcd ((hp.pow_dvd_iff_le_factorization hx.ne').mpr (le_refl v)) hpow
    have impossible : p^(v+1) ∣ x := by
      calc
        p^(v+1) = p^v*p := pow_succ _ _
        _ ∣ g*(x/g) := Nat.mul_dvd_mul hvg h
        _ = x := identity
    have bad : v+1 ≤ v := (hp.pow_dvd_iff_le_factorization hx.ne').mp impossible
    exact (Nat.not_succ_le_self v) bad
  · rintro ⟨h, hnot⟩
    have hm : p ∣ g*(x/g) := by
      rw [identity]
      exact h
    exact (hp.dvd_mul.mp hm).resolve_left (fun pg => hnot (hp.dvd_of_dvd_pow (pg.trans hy)))

/-- For a written least period the quotient removes exactly the undesired lower periods. -/
theorem prime_dvd_stripped_state_iff {p t d e : ℕ} (hp : p.Prime)
    (hd : 0 < d) (per : LeastStatePeriod p t) :
    p ∣ stripSupport (stateGcd (6*d)) (stateGcd (6*e)) ↔
    t / t.gcd 6 ∣ d ∧ ¬ t / t.gcd 6 ∣ e := by
  have hstate : 0 < stateGcd (6*d) :=
    Nat.gcd_pos_of_pos_left _ (Nat.fib_pos.mpr (Nat.mul_pos (by decide) hd))
  rw [prime_dvd_stripSupport_iff hstate hp, normalized_period_support per,
    normalized_period_support per]

end A154258.StateGCD

#print axioms A154258.StateGCD.stateGcd_gcd
#print axioms A154258.StateGCD.normalized_period_support
#print axioms A154258.StateGCD.prime_dvd_stripSupport_iff
#print axioms A154258.StateGCD.prime_dvd_stripped_state_iff
