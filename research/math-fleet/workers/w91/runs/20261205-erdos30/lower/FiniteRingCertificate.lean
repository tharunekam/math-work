import Mathlib.Algebra.Field.IsField
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.OrderOfElement

/-! Soundness of multiplicative-order certificates in a finite ring. -/

namespace W91.FiniteRingCertificate

/-- These tests use only natural-number factorization and powers in the ring. -/
def checks {R : Type*} [Monoid R] (x : R) (m : ℕ) : Prop :=
  x^m = 1 ∧ ∀ p ∈ m.primeFactors, x^(m/p) ≠ 1

theorem order_eq_of_checks {R : Type*} [Monoid R] (x : R) (m : ℕ) (hm : 0 < m)
    (hc : checks x m) : orderOf x = m := by
  apply orderOf_eq_of_pow_and_pow_div_prime hm hc.1
  intro p hp hd
  exact hc.2 p (Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne'⟩)

/-- A certified element of order card(R)−1 parametrizes all nonzero elements,
even when the ring was originally presented as a possibly reducible quotient. -/
theorem exists_power_of_checks {R : Type*} [CommRing R] [Nontrivial R] [Fintype R]
    (x : R) (m : ℕ) (hm : 0 < m) (hsize : Fintype.card R = m+1)
    (hc : checks x m) (a : R) (ha : a ≠ 0) : ∃ i : Fin m, x^i.val = a := by
  classical
  have ho := order_eq_of_checks x m hm hc
  have hu : IsUnit x := (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hc.1⟩).isUnit
  let f : Option (Fin m) → R
    | none => 0
    | some i => x^i.val
  have hinj : Function.Injective f := by
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some j => exact False.elim ((hu.pow j.val).ne_zero h.symm)
    | some i =>
      cases v with
      | none => exact False.elim ((hu.pow i.val).ne_zero h)
      | some j =>
        apply congrArg some
        apply Fin.ext
        apply (pow_injOn_Iio_orderOf (x := x)) ?_ ?_ h
        · change i.val < orderOf x
          rw [ho]
          exact i.isLt
        · change j.val < orderOf x
          rw [ho]
          exact j.isLt
  have hcard : Fintype.card (Option (Fin m)) = Fintype.card R := by simp [hsize]
  obtain ⟨v,hv⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hcard⟩).2 a
  cases v with
  | none => exact False.elim (ha hv.symm)
  | some i => exact ⟨i,hv⟩

theorem isField_of_checks {R : Type*} [CommRing R] [Nontrivial R] [Fintype R]
    (x : R) (m : ℕ) (hm : 0 < m) (hsize : Fintype.card R = m+1)
    (hc : checks x m) : IsField R := by
  have hx : IsUnit x := (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hc.1⟩).isUnit
  refine ⟨⟨0,1,zero_ne_one⟩, mul_comm, ?_⟩
  intro a ha
  obtain ⟨i,hi⟩ := exists_power_of_checks x m hm hsize hc a ha
  have hu : IsUnit a := hi ▸ hx.pow i.val
  obtain ⟨u,rfl⟩ := hu
  exact ⟨↑u⁻¹, by simp⟩

end W91.FiniteRingCertificate
