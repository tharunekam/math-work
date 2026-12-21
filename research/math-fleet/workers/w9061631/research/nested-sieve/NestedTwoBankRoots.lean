import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic

/-! Distinct first-branch roots and their separation from the reverse
branch at a sufficiently large sieving prime. -/

namespace SierpinskiNestedTwoBanks

/-- A prime hitting two affine first-branch cofactors determines the
same multiplier in the range below that prime. -/
theorem first_roots_disjoint {p q s t : ℕ} (prime : q.Prime)
    (sSmall : s<q) (tSmall : t<q) (first : q∣s*p+1) (second : q∣t*p+1) :
    s=t := by
  have cop : q.Coprime p := prime.coprime_iff_not_dvd.mpr (by
    intro bad
    have product : q∣s*p := dvd_mul_of_dvd_right bad s
    have one : q∣1 := (Nat.dvd_add_iff_right product).mpr first
    have tiny := Nat.le_of_dvd (by decide : 0<1) one
    have size := prime.two_le
    omega)
  have eqn := (Nat.modEq_zero_iff_dvd.mpr first).trans
    (Nat.modEq_zero_iff_dvd.mpr second).symm
  have eqm := Nat.ModEq.add_right_cancel' 1 eqn
  have reduced := Nat.ModEq.cancel_right_of_coprime cop eqm
  change s%q=t%q at reduced
  simpa only [Nat.mod_eq_of_lt sSmall,Nat.mod_eq_of_lt tSmall] using reduced

/-- A simultaneous first- and reverse-root hit forces sd=1 modulo q.
This prevents collisions for 1<sd<q, even for a composite q. -/
theorem crossed_roots_disjoint {p q s d : ℕ} (large : 1<s*d) (small : s*d<q)
    (first : q∣s*p+1) (second : q∣p+d) : False := by
  have product : q∣s*p+s*d := by
    rw [←Nat.mul_add]
    exact dvd_mul_of_dvd_right second s
  have same := (Nat.modEq_zero_iff_dvd.mpr first).trans
    (Nat.modEq_zero_iff_dvd.mpr product).symm
  have reduced := Nat.ModEq.add_left_cancel' (s*p) same
  change 1%q=(s*d)%q at reduced
  rw [Nat.mod_eq_of_lt (by omega : 1<q),Nat.mod_eq_of_lt small] at reduced
  omega

end SierpinskiNestedTwoBanks
