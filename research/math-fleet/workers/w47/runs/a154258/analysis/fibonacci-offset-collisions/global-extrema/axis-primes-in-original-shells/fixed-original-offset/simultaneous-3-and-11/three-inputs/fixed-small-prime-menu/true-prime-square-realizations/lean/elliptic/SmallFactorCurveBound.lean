import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace A154258.Elliptic

/-- A finite code for every original nonsingular point. The sign distinguishes
the two points of any occupied vertical fiber. -/
private theorem affinePointCode_surjective {ℓ : ℕ} [Fact ℓ.Prime]
    (W : WeierstrassCurve.Affine (ZMod ℓ)) :
    ∃ decode : Option (ZMod ℓ × Bool) → W.Point, Function.Surjective decode := by
  classical
  let anchor (x : ZMod ℓ) : W.Point :=
    if h : ∃ y : ZMod ℓ, W.Nonsingular x y then .some x h.choose h.choose_spec else .zero
  let decode : Option (ZMod ℓ × Bool) → W.Point
    | none => .zero
    | some (x,true) => anchor x
    | some (x,false) => -anchor x
  have onto : Function.Surjective decode := by
    intro P
    cases P with
    | zero => exact ⟨none,rfl⟩
    | some x y h =>
      have occupied : ∃ v : ZMod ℓ, W.Nonsingular x v := ⟨y,h⟩
      have anchor_eq : anchor x = .some x occupied.choose occupied.choose_spec := by
        simp only [anchor,dif_pos occupied]
      have alternatives : (.some x y h : W.Point) = anchor x ∨
          (.some x y h : W.Point) = -anchor x := by
        rw [anchor_eq]
        exact (WeierstrassCurve.Affine.Point.X_eq_iff (h₁:=h) (h₂:=occupied.choose_spec)).mp rfl
      rcases alternatives with first | second
      · exact ⟨some (x,true),first.symm⟩
      · exact ⟨some (x,false),second.symm⟩
  exact ⟨decode, onto⟩

/-- The nonsingular point group, including the point at infinity, has at
most two points above each field element and one further point. This applies
to the short model with coefficients (0,0,0,A,B) in every characteristic. -/
theorem affinePointCard_le {ℓ : ℕ} [Fact ℓ.Prime]
    (W : WeierstrassCurve.Affine (ZMod ℓ)) : Nat.card W.Point ≤ 2*ℓ+1 := by
  obtain ⟨decode, onto⟩ := affinePointCode_surjective W
  calc
    _ ≤ Nat.card (Option (ZMod ℓ × Bool)) := Nat.card_le_card_of_surjective decode onto
    _ = 2*ℓ+1 := by
      rw [Nat.card_eq_fintype_card]
      simp [Fintype.card_option, Fintype.card_prod, ZMod.card, Nat.mul_comm]

/-- A nonzero reduced point annihilated by the prime q has exact order q. -/
theorem reduced_prime_order_le {ℓ q : ℕ} [Fact ℓ.Prime] (hq : q.Prime)
    (W : WeierstrassCurve.Affine (ZMod ℓ)) (P : W.Point) (annihilates : q • P=0)
    (live : P≠0) : q≤2*ℓ+1 := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨decode, onto⟩ := affinePointCode_surjective W
  haveI : Finite W.Point := Finite.of_surjective decode onto
  have order : addOrderOf P=q := addOrderOf_eq_prime annihilates live
  calc
    q = addOrderOf P := order.symm
    _ ≤ Nat.card W.Point := addOrderOf_le_card
    _ ≤ _ := affinePointCard_le W

/-- The witness needed after reducing a certificate modulo a prime divisor.
The curve may depend on the divisor. -/
def HasReducedCurveOrder (ℓ q : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ (W : WeierstrassCurve.Affine (ZMod ℓ)) (P : W.Point), q • P=0 ∧ P≠0

/-- Exclude a putative small prime divisor using only the elementary
point count. The trace or addition-chain checker supplies the reduced point. -/
theorem no_small_factor_curve_order {n q ℓ : ℕ} [Fact ℓ.Prime] (hq : q.Prime)
    (large : 4*n<(q-1)^2) (small : ℓ^2≤n) (witness : HasReducedCurveOrder ℓ q) : False := by
  obtain ⟨W,P,annihilates,live⟩ := witness
  have count := reduced_prime_order_le hq W P annihilates live
  have pred : q-1≤2*ℓ := by omega
  have squared : (q-1)^2≤(2*ℓ)^2 := Nat.pow_le_pow_left pred 2
  nlinarith only [large,small,squared]

/-- Elliptic primality criterion suitable for certificates with large prime
cofactor q and (q−1)^2 > 4n. No Hasse bound is used. -/
theorem prime_of_small_factor_curve_order {n q : ℕ} (hn : 2≤n) (hq : q.Prime)
    (large : 4*n<(q-1)^2)
    (witness : ∀ (ℓ : ℕ) (hℓ : ℓ.Prime), ℓ∣n → ℓ^2≤n →
      @HasReducedCurveOrder ℓ q ⟨hℓ⟩) : n.Prime := by
  by_contra composite
  let ℓ := n.minFac
  have prime : ℓ.Prime := Nat.minFac_prime (by omega)
  haveI : Fact ℓ.Prime := ⟨prime⟩
  have small : ℓ^2≤n := Nat.minFac_sq_le_self (by omega) composite
  exact no_small_factor_curve_order hq large small (witness ℓ prime (Nat.minFac_dvd n) small)

end A154258.Elliptic
