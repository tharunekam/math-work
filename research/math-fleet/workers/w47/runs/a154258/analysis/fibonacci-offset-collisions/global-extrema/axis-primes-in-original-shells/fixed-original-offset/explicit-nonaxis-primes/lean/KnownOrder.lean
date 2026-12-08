import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic
import KernelPratt

namespace A154258.Pocklington
open A154258.KernelPratt

def lowBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => decide (n%2=1) :: lowBits k (n/2)

/-- A unit-difference certificate keeps the requisite order modulo every prime divisor. -/
theorem prime_of_large_order {n F : ℕ} (hn : 1 < n) (hF : 0 < F)
    (large : n < F^2) (w : ZMod n) (full : w^F = 1)
    (units : ∀ q : ℕ, q.Prime → q ∣ F → ∃ v : ZMod n, (w^(F/q)-1)*v = 1) :
    n.Prime := by
  by_contra composite
  let l := n.minFac
  have lp : l.Prime := Nat.minFac_prime (ne_of_gt hn)
  letI : Fact l.Prime := ⟨lp⟩
  let f := ZMod.castHom (Nat.minFac_dvd n) (ZMod l)
  have primeFull : (f w)^F = 1 := by
    simpa only [map_pow,map_one] using congrArg f full
  have nz : f w ≠ 0 := by
    intro h
    rw [h,zero_pow (ne_of_gt hF)] at primeFull
    exact zero_ne_one primeFull
  have ord : orderOf (f w) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF primeFull
    intro q hq hd eq
    obtain ⟨v,hv⟩ := units q hq hd
    have killed := congrArg f hv
    simp only [map_mul,map_sub,map_pow,map_one,eq,sub_self,zero_mul] at killed
    exact zero_ne_one killed
  have dd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ord] at dd
  have below : F ≤ l-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt lp.one_lt) dd
  have least : l^2 ≤ n := Nat.minFac_sq_le_self (by omega) composite
  have le : F ≤ l := by omega
  have sqle : F^2 ≤ l^2 := Nat.pow_le_pow_left le 2
  omega

theorem unit_check (n w e v : ℕ) (bs : List Bool) (digits : value bs = e)
    (check : ((modPow n w bs : ZMod n)-1)*(v : ZMod n) = 1) :
    ∃ u : ZMod n, ((w : ZMod n)^e-1)*u = 1 := by
  refine ⟨(v : ZMod n), ?_⟩
  simpa only [modPow_cast,digits] using check

theorem prime_divisor_two_power {q a : ℕ} (hq : q.Prime) (h : q ∣ 2^a) : q=2 :=
  (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)

theorem prime_divisor_eight_times {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    (h : q ∣ 8*r) : q=2 ∨ q=r := by
  rcases hq.dvd_mul.mp h with h|h
  · exact Or.inl (prime_divisor_two_power (a:=3) hq (by simpa using h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq hr).mp h)

#print axioms prime_of_large_order
end A154258.Pocklington
