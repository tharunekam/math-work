module
prelude
public import SurvivingBounds
public import SecondPrimes
public import FactoredUnitary
public import Init.Data.Fin.Lemmas
public section

namespace NextSeedBounds
open DirectReturnEndpointSieve

private inductive Reason
  | first
  | factor (d : Nat)
  | evenNegative (e : Nat)
  | oddReturn (e : Nat)

private def valid (k base q : Nat) : Reason → Prop
  | .first => q = base
  | .factor d => 1 < d ∧ d < q ∧ q % d = 0
  | .evenNegative e => e%2 = 0 ∧
      ReturnPower.powMod q (DirectReturnPower.squarePow q 53 k) e = q-1
  | .oddReturn e => e%2 = 1 ∧
      ReturnPower.powMod q (DirectReturnPower.squarePow q 53 k) e = 1

private instance (k base q : Nat) (w : Reason) : Decidable (valid k base q w) := by
  cases w <;> unfold valid <;> infer_instance

private theorem reject {q base k t : Nat} (large : 2 < q) (above : base < q)
    (prime : PrimeDivisors q) (odd : t%2=1) (hit : q ∣ 53^(2^k*t)+1)
    (w : Reason) (good : valid k base q w) : False := by
  have neg := DirectReturnSecond.negative_seed (a := DirectReturnPower.squarePow q 53 k)
    (by omega) rfl hit
  cases w with
  | first =>
    change q = base at good
    omega
  | factor d =>
    obtain ⟨lo, hi, zero⟩ := good
    rcases prime.2 d (Nat.dvd_of_mod_eq_zero zero) with h | h <;> omega
  | evenNegative e =>
    obtain ⟨par, ret⟩ := good
    rw [ReturnPower.powMod_eq] at ret
    exact DirectReturnSecond.no_odd_negative_of_even_negative large par ret odd neg
  | oddReturn e =>
    obtain ⟨par, ret⟩ := good
    rw [ReturnPower.powMod_eq] at ret
    exact DirectReturnSecond.no_negative_of_odd_return large par ret neg

private theorem clearRows {k base step D q t : Nat} (large : 2 < q) (above : base < q)
    (gap : step ∣ q-base) (prime : PrimeDivisors q) (odd : t%2=1)
    (hit : q ∣ 53^(2^k*t)+1) (rows : Fin D → Reason)
    (cert : ∀ i : Fin D, valid k base (base+step*i.val) (rows i)) : base+step*D ≤ q := by
  obtain ⟨i, hi⟩ := gap
  have eq : q = base+step*i := by omega
  by_cases small : i < D
  · let j : Fin D := ⟨i, small⟩
    have h := cert j
    change valid k base (base+step*i) (rows j) at h
    rw [← eq] at h
    exact False.elim (reject large above prime odd hit (rows j) h)
  · exact eq ▸ Nat.add_le_add_left (Nat.mul_le_mul_left step (by omega)) base

private def rows18 (i : Fin 11) : Reason :=
  ([.first, .evenNegative 69826, .factor 248461, .factor 83, .factor 5, .factor 17,
    .factor 7, .factor 92801, .factor 41, .factor 5, .factor 13] : List Reason)[i.val]?.getD .first

private theorem cert18 : ∀ i : Fin 11, valid 18 210817253377
    (210817253377 + 8836349952*i.val) (rows18 i) := by decide +kernel

/-- Lower bound for an odd-seed prime after deleting the impossible first endpoint. -/
theorem lower18 {q t : Nat} (prime : PrimeDivisors q)
    (cls : q % (3*2^(18+2)) = 1) (ret : 53^2 ∣ q+1) (different : q ≠ 210817253377)
    (odd : t%2=1) (hit : q ∣ 53^(2^18*t)+1) : 308017102849 ≤ q := by
  have cut := EndpointSurvivingBounds.after18 prime cls ret different
  have above : 210817253377 < q := Nat.lt_of_lt_of_le (by decide) cut
  have large : 2 < q := Nat.lt_of_lt_of_le (by decide) cut
  have gap := EndpointSurvivingBounds.stride (base := 210817253377) (by decide) cls (by decide) ret (by decide)
  change 8836349952 ∣ q-210817253377 at gap
  exact clearRows large above gap prime odd hit rows18 cert18

private def rows24 (i : Fin 81) : Reason :=
  ([.first, .factor 67, .factor 88997, .factor 5, .factor 41, .factor 211,
    .factor 13, .factor 181, .factor 5, .factor 241, .factor 7, .factor 757,
    .factor 6563, .factor 5, .factor 17, .factor 199, .factor 19, .factor 7,
    .factor 5, .factor 13, .factor 23, .factor 11, .oddReturn 33837, .factor 5,
    .factor 7, .evenNegative 87380, .factor 1429283, .evenNegative 92998, .factor 5, .factor 31,
    .oddReturn 60855, .factor 7, .factor 11, .factor 5, .factor 89, .factor 19,
    .oddReturn 354837, .factor 4834441, .factor 5, .factor 28837, .factor 2143, .factor 43,
    .factor 317, .factor 5, .factor 107, .factor 7, .factor 1130677, .factor 97,
    .factor 5, .factor 179, .factor 1487, .evenNegative 160414, .factor 7, .factor 5,
    .factor 11, .evenNegative 514950, .factor 37, .factor 467, .factor 5, .factor 7,
    .factor 31, .factor 14699, .factor 15803, .factor 5, .factor 10259, .factor 11,
    .factor 7, .factor 141371, .factor 5, .factor 389, .factor 101, .factor 13,
    .factor 29, .factor 5, .factor 5233, .factor 277, .factor 11, .factor 3643,
    .factor 5, .factor 9257, .factor 7] : List Reason)[i.val]?.getD .first

private theorem cert24 : ∀ i : Fin 81, valid 24 3453757685761
    (3453757685761 + 565526396928*i.val) (rows24 i) := by decide +kernel

/-- Lower bound for an odd-seed prime after deleting the impossible first endpoint. -/
theorem lower24 {q t : Nat} (prime : PrimeDivisors q)
    (cls : q % (3*2^(24+2)) = 1) (ret : 53^2 ∣ q+1) (different : q ≠ 3453757685761)
    (odd : t%2=1) (hit : q ∣ 53^(2^24*t)+1) : 49261395836929 ≤ q := by
  have cut := EndpointSurvivingBounds.after24 prime cls ret different
  have above : 3453757685761 < q := Nat.lt_of_lt_of_le (by decide) cut
  have large : 2 < q := Nat.lt_of_lt_of_le (by decide) cut
  have gap := EndpointSurvivingBounds.stride (base := 3453757685761) (by decide) cls (by decide) ret (by decide)
  change 565526396928 ∣ q-3453757685761 at gap
  exact clearRows large above gap prime odd hit rows24 cert24

end NextSeedBounds
