import Mathlib

namespace A154258.ElementaryEC

open Function

private theorem two_roots {K : Type*} [Field K] {y z t : K}
    (hy : y^2 = t) (hz : z^2 = t) : y = z ∨ y = -z := by
  have h : (y-z)*(y+z) = 0 := by linear_combination hy - hz
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem square_graph_card {K : Type*} [Field K] [Fintype K] (g : K → K) :
    Nat.card {v : K × K // v.2^2 = g v.1} ≤ 2 * Fintype.card K := by
  classical
  let root (x : K) : K := if h : ∃ y : K, y^2 = g x then h.choose else 0
  have root_spec (x y : K) (hy : y^2 = g x) : (root x)^2 = g x := by
    have h : ∃ y : K, y^2 = g x := ⟨y, hy⟩
    simpa only [root, dif_pos h] using h.choose_spec
  let tag : {v : K × K // v.2^2 = g v.1} → K × Bool :=
    fun v => (v.val.1, decide (v.val.2 = root v.val.1))
  have injective : Injective tag := by
    rintro ⟨⟨x,y⟩,hy⟩ ⟨⟨x',y'⟩,hy'⟩ h
    have hx : x = x' := congrArg Prod.fst h
    subst x'
    have eh : decide (y = root x) = decide (y' = root x) := congrArg Prod.snd h
    have equiv : y = root x ↔ y' = root x := by
      constructor
      · intro h1
        have h2 : decide (y' = root x) = true := by simpa [h1] using eh.symm
        exact of_decide_eq_true h2
      · intro h1
        have h2 : decide (y = root x) = true := by simpa [h1] using eh
        exact of_decide_eq_true h2
    have hy0 : y^2 = g x := hy
    have hy1 : y'^2 = g x := hy'
    have same : y = y' := by
      by_cases e : y = root x
      · exact e.trans (equiv.mp e).symm
      · have e' : y' ≠ root x := fun h => e (equiv.mpr h)
        have h0 := (two_roots hy0 (root_spec x y hy0)).resolve_left e
        have h1 := (two_roots hy1 (root_spec x y hy0)).resolve_left e'
        exact h0.trans h1.symm
    exact Subtype.ext (Prod.ext rfl same)
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Nat.mul_comm] using
    (Fintype.card_le_of_injective tag injective)

def shortCurve {K : Type*} [Field K] (a b : K) : WeierstrassCurve.Affine K :=
  ⟨0, 0, 0, a, b⟩

theorem short_curve_card {K : Type*} [Field K] [Fintype K] (a b : K) :
    Nat.card (shortCurve a b).Point ≤ 2 * Fintype.card K + 1 := by
  classical
  let W := shortCurve a b
  let X := {v : K × K // W.Nonsingular v.1 v.2}
  let Y := {v : K × K // v.2^2 = v.1^3 + a*v.1 + b}
  let lift : X → Y := fun v => ⟨v.val, by
    have equation := ((WeierstrassCurve.Affine.nonsingular_iff' _ _).mp v.property).1
    have h := (WeierstrassCurve.Affine.equation_iff _ _).mp equation
    simpa [W, shortCurve] using h⟩
  have inj : Injective lift := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : Y => z.val) h)
  have bound : Nat.card X ≤ 2 * Fintype.card K :=
    (Nat.card_le_card_of_injective lift inj).trans (square_graph_card (fun x => x^3+a*x+b))
  change Nat.card W.Point ≤ _
  rw [Nat.card_congr W.nonsingularPointEquiv]
  change Nat.card (Option X) ≤ _
  simpa [Nat.card_eq_fintype_card] using Nat.add_le_add_right bound 1

/-- A prime-order point on the reduced curve for every possible small prime
divisor is sufficient when the order exceeds the elementary point bound. -/
theorem prime_of_reduced_points (n q a b : ℕ) (hn : 1 < n) (hq : q.Prime)
    (large : 4*n < (q-1)^2)
    (points : ∀ (p : ℕ) (hp : p.Prime), p ∣ n → p^2 ≤ n →
      letI : Fact p.Prime := ⟨hp⟩
      ∃ Q : (shortCurve (a : ZMod p) (b : ZMod p)).Point, Q ≠ 0 ∧ q • Q = 0) :
    n.Prime := by
  classical
  by_contra composite
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact q.Prime := ⟨hq⟩
  let W := shortCurve (a : ZMod p) (b : ZMod p)
  have small : p^2 ≤ n := by
    simpa only [pow_two] using (Nat.minFac_sq_le_self (by omega : 0 < n) composite)
  obtain ⟨Q, nonzero, killed⟩ := points p hp (Nat.minFac_dvd n) small
  let X := {xy : ZMod p × ZMod p // W.Nonsingular xy.1 xy.2}
  let e : W.Point ≃ Option X := W.nonsingularPointEquiv
  let _ : Fintype W.Point := Fintype.ofEquiv (Option X) e.symm
  have order : addOrderOf Q = q := addOrderOf_eq_prime killed nonzero
  have lower : q ≤ Nat.card W.Point := by
    rw [Nat.card_eq_fintype_card, ← order]
    exact Nat.le_of_dvd Fintype.card_pos addOrderOf_dvd_card
  have upper : Nat.card W.Point ≤ 2*p+1 := by
    simpa [W, ZMod.card] using short_curve_card (a : ZMod p) (b : ZMod p)
  have h : q - 1 ≤ 2*p := by omega
  have sq := Nat.mul_le_mul h h
  nlinarith only [large, small, sq]

end A154258.ElementaryEC
