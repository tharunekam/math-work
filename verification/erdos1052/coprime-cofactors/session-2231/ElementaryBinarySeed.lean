module
prelude
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Group.Nat.Even

/-! An elementary supplementary law for 2, using the fourth roots of unity modulo a prime. -/
namespace BinaryCofactor53

public theorem elementary_binary_seed {q d : ℕ} (prime : q.Prime) (shape : q = 4*d+1) (odd : Odd d) :
    q ∣ 2^(2*d)+1 := by
  let : Fact q.Prime := ⟨prime⟩
  have dp : 0 < d := by obtain ⟨j, hj⟩ := odd; omega
  have card : Fintype.card (ZMod q)ˣ = 4*d := by
    rw [Fintype.card_units, ZMod.card]
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod q)ˣ)
  rw [Nat.card_eq_fintype_card, card] at hg
  have fourth : g^(4*d) = 1 := hg ▸ pow_orderOf_eq_one g
  have half : g^(2*d) ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hg] at hd
    have := Nat.le_of_dvd (by omega : 0 < 2*d) hd
    omega
  let w : ZMod q := (g : ZMod q)^d
  have top : (w^2)^2 = 1 := by
    change (((g : ZMod q)^d)^2)^2 = 1
    rw [← pow_mul, ← pow_mul, show d*(2*2) = 4*d by omega]
    exact congrArg Units.val fourth
  have bot : w^2 ≠ 1 := by
    intro h
    apply half
    apply Units.ext
    change (g : ZMod q)^(2*d) = 1
    simpa only [w, ← pow_mul, Nat.mul_comm d 2] using h
  have sq : w^2 = -1 := (sq_eq_one_iff.mp top).resolve_left bot
  have two : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have nonzero : 1+w ≠ 0 := by
    intro h
    have one : w = -1 := by
      calc w = (1+w)-1 := by ring
           _ = -1 := by rw [h]; ring
    rw [one] at sq
    apply two
    calc (2 : ZMod q) = (-1)^2 - (-1) := by ring
         _ = 0 := sub_eq_zero.mpr sq
  let u : (ZMod q)ˣ := Units.mk0 (1+w) nonzero
  have pu : u^(4*d) = 1 := by simpa only [card] using (pow_card_eq_one (x := u))
  have p : (1+w)^(4*d) = 1 := congrArg Units.val pu
  have double : (1+w)^2 = 2*w := by
    calc (1+w)^2 = (w^2+1)+2*w := by ring
         _ = 2*w := by rw [sq]; ring
  have pp : (2*w)^(2*d) = 1 := by
    rw [← double, ← pow_mul, show 2*(2*d)=4*d by omega]
    exact p
  rw [mul_pow, pow_mul w 2 d, sq, odd.neg_one_pow] at pp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have hneg : -((2 : ZMod q)^(2*d)) = 1 := by simpa only [mul_neg_one] using pp
  have ans : (2 : ZMod q)^(2*d) = -1 := by
    simpa only [neg_neg] using congrArg Neg.neg hneg
  rw [ans, neg_add_cancel]

end BinaryCofactor53
