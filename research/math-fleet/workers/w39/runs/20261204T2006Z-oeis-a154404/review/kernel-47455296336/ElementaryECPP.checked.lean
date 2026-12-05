import Mathlib

/- A proposed standalone test for the LTS Mathlib v4.33.1 pin.
   The hypothesis 'hreduce' is an explicit proof obligation for a numerical
   ECPP replay. It is not a primality test or an assumption about Nat.Prime n.
   No import beyond Mathlib, no native_decide, and no added axiom. -/

namespace W39ElementaryECPP

private theorem sign_separates_roots {p : ℕ} [Fact p.Prime] {y z : ZMod p}
    (hquad : y ^ 2 = z ^ 2)
    (hbit : decide (y.val ≤ (-y).val) = decide (z.val ≤ (-z).val)) : y = z := by
  have hprod : (y - z) * (y + z) = 0 := by linear_combination hquad
  rcases mul_eq_zero.mp hprod with h | h
  · exact sub_eq_zero.mp h
  · have hy : y = -z := by linear_combination h
    subst y
    rw [neg_neg] at hbit
    apply ZMod.val_injective p
    by_cases a : (-z).val ≤ z.val <;> by_cases b : z.val ≤ (-z).val <;>
      simp [a, b] at hbit <;> omega

/-- For a short curve the x-coordinate and one comparison bit recover an affine point. -/
theorem prime_order_bound {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (W : WeierstrassCurve.Affine (ZMod p)) (Q : W.Point)
    (ha : W.a₁ = 0) (hb : W.a₃ = 0) (hQ : Q ≠ 0) (hmul : q • Q = 0) :
    q ≤ 2 * p + 1 := by
  classical
  let encode : W.Point → Option (ZMod p × Bool) := fun P =>
    match P with
    | .zero => none
    | .some x y _ => some (x, decide (y.val ≤ (-y).val))
  have henc : Function.Injective encode := by
    intro P R he
    cases P with
    | zero => cases R <;> simp_all [encode]
    | some x y hy =>
      cases R with
      | zero => simp [encode] at he
      | some u v hv =>
        simp only [encode, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, hbit⟩ := he
        have h₁ := (W.equation_iff _ _).mp hy.1
        have h₂ := (W.equation_iff _ _).mp hv.1
        simp only [ha, hb, zero_mul, add_zero] at h₁ h₂
        have heq : y = v := sign_separates_roots (h₁.trans h₂.symm) hbit
        subst v
        rfl
  letI : Fintype W.Point := Fintype.ofInjective encode henc
  calc
    q = addOrderOf Q := (addOrderOf_eq_prime hmul hQ).symm
    _ ≤ Fintype.card W.Point := addOrderOf_le_card_univ
    _ ≤ Fintype.card (Option (ZMod p × Bool)) := Fintype.card_le_of_injective encode henc
    _ = 2 * p + 1 := by simp [Nat.mul_comm]

/-- The remaining Jacobian replay obligation supplies an actual reduced point
    for every prime divisor of n. The theorem only needs its least prime divisor. -/
theorem prime_of_reduced_torsion {n q : ℕ} (hn : 1 < n) (hq : q.Prime)
    (hsize : 2 * n.sqrt + 1 < q)
    (hreduces : ∀ (p : ℕ) [Fact p.Prime], p ∣ n →
      ∃ (W : WeierstrassCurve.Affine (ZMod p)) (Q : W.Point),
        W.a₁ = 0 ∧ W.a₃ = 0 ∧ Q ≠ 0 ∧ q • Q = 0) :
    n.Prime := by
  by_contra hnot
  let p := Nat.minFac n
  letI : Fact p.Prime := ⟨Nat.minFac_prime (by omega : n ≠ 1)⟩
  letI : Fact q.Prime := ⟨hq⟩
  have hp : p ∣ n := Nat.minFac_dvd n
  obtain ⟨W, Q, ha, hb, hQ, hmul⟩ := hreduces p hp
  have hl : q ≤ 2 * p + 1 := prime_order_bound W Q ha hb hQ hmul
  have hs : p ≤ n.sqrt := Nat.le_sqrt'.2 (Nat.minFac_sq_le_self (by omega) hnot)
  omega

end W39ElementaryECPP

#print axioms W39ElementaryECPP.prime_order_bound

#print axioms W39ElementaryECPP.prime_of_reduced_torsion
