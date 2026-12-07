import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! A bound for prime-count growth from an interval whose length is at most its starting point. -/
open scoped BigOperators
namespace W854.OriginalCover

theorem interval_rank_budget {x y e : ℕ} (lower : x ≤ y) (upper : y ≤ x+x)
    (mass : 2^e ≤ x+1) :
    e * (Nat.primeCounting y - Nat.primeCounting x) ≤ y := by
  classical
  have sub : x.primesLE ⊆ y.primesLE := by
    intro p hp
    obtain ⟨small,prime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨small.trans lower,prime⟩
  let D := y.primesLE \ x.primesLE
  have card : D.card = Nat.primeCounting y - Nat.primeCounting x := by
    simpa only [D,Nat.primesLE_card_eq_primeCounting] using Finset.card_sdiff_of_subset sub
  have fact : (∏ p ∈ D, p) * primorial x = primorial y := by
    simpa only [D,primorial_eq_prod_primesLE] using Finset.prod_sdiff (f := fun p : ℕ => p) sub
  have prim := primorial_add_le (m := x) (n := y-x) (by omega)
  rw [show x+(y-x)=y by omega, ←fact, Nat.mul_comm (primorial x) _] at prim
  have small := Nat.le_of_mul_le_mul_right prim (primorial_pos x)
  have factors : (∏ _p ∈ D, 2^e) ≤ ∏ p ∈ D, p := by
    apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
    intro p hp
    obtain ⟨large,out⟩ := Finset.mem_sdiff.mp hp
    have prime := (Nat.mem_primesLE.mp large).2
    have gt : x < p := by
      by_contra! bad
      exact out (Nat.mem_primesLE.mpr ⟨bad,prime⟩)
    exact mass.trans gt
  have power : 2^(e*D.card) ≤ 2^y := by
    rw [pow_mul]
    simpa only [Finset.prod_const] using factors.trans (small.trans (Nat.choose_le_two_pow y x))
  rw [←card]
  exact (Nat.pow_le_pow_iff_right (show 1 < (2:ℕ) by decide)).mp power

theorem propagate_fifteen (base : ∀ n ≤ 2147483648, 15*Nat.primeCounting n ≤ n+1036012) :
    ∀ n : ℕ, 15*Nat.primeCounting n ≤ n+1036012 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n previous =>
    by_cases small : n ≤ 2147483648
    · exact base n small
    let x := (n+1)/2
    have lx : x ≤ n := by dsimp [x]; omega
    have below := previous x (by dsimp [x]; omega)
    have budget := interval_rank_budget (x := x) (y := n) (e := 30) lx
      (by dsimp [x]; omega) (by change 1073741824 ≤ (n+1)/2+1; omega)
    have ordered := Nat.monotone_primeCounting lx
    dsimp [x] at below budget ordered
    omega

end W854.OriginalCover

#print axioms W854.OriginalCover.interval_rank_budget
#print axioms W854.OriginalCover.propagate_fifteen
