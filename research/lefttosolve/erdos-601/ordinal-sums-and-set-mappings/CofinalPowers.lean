import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Cardinal.Aleph

/-! Countable cofinal sequences and cofinality of their powers of omega. -/

namespace OrdinalRay.OrdinalModel

open Ordinal Order
open scoped Cardinal

/-- Enumerate a countable limit and take successive finite maxima. All selected
exponents are positive and strictly below the limit. -/
theorem cofinal_exponents (δ : Ordinal.{0}) (limit : IsSuccLimit δ)
    (countable : δ.card ≤ Cardinal.aleph0) :
    ∃ f : ℕ → Ordinal.{0}, Monotone f ∧ (∀ n, 0 < f n ∧ f n < δ) ∧
      ∀ γ < δ, ∃ n, γ < f n := by
  classical
  let : Countable δ.ToType := Cardinal.mk_le_aleph0_iff.mp (by
    rw [Cardinal.mk_toType]
    exact countable)
  let : Nonempty δ.ToType := ⟨Ordinal.ToType.mk ⟨0, limit.bot_lt⟩⟩
  obtain ⟨e, onto⟩ := exists_surjective_nat δ.ToType
  let g (n : ℕ) := (e n).toOrd.val
  let f : ℕ → Ordinal := Nat.rec (succ (g 0)) (fun n x => max x (succ (g (n+1))))
  have seen (n : ℕ) : succ (g n) ≤ f n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have below (n : ℕ) : f n < δ := by
    induction n with
    | zero => exact limit.succ_lt (e 0).toOrd.property
    | succ n ih => exact max_lt ih (limit.succ_lt (e (n+1)).toOrd.property)
  refine ⟨f, monotone_nat_of_le_succ (fun n => le_max_left _ _),
    fun n => ⟨(show 0 ≤ g n from zero_le).trans_lt ((lt_succ _).trans_le (seen n)), below n⟩, ?_⟩
  intro γ hγ
  obtain ⟨n, hn⟩ := onto (Ordinal.ToType.mk ⟨γ,hγ⟩)
  have eq : g n = γ := by
    change (Ordinal.ToType.mk.symm (e n)).val = γ
    rw [hn, OrderIso.symm_apply_apply]
  refine ⟨n, ?_⟩
  rw [← eq]
  exact (lt_succ (g n)).trans_le (seen n)

theorem omega_powers_cofinal {δ : Ordinal.{0}} (hd : δ ≠ 0) (f : ℕ → Ordinal)
    (increases : Monotone f) (exceeds : ∀ γ < δ, ∃ n, γ < f n)
    (A : Set ℕ) (many : A.Infinite) (β : Ordinal.{0}) (bounds : ∀ n ∈ A, ω ^ f n ≤ β) :
    ω ^ δ ≤ β := by
  by_contra! bad
  obtain ⟨γ, hγ, k, hk⟩ := (Ordinal.lt_omega0_opow hd).mp bad
  obtain ⟨m, hm⟩ := exceeds γ hγ
  obtain ⟨n, hn, far⟩ := many.exists_notMem_finset (Finset.range m)
  have mn : m ≤ n := Nat.le_of_not_gt (fun h => far (Finset.mem_range.mpr h))
  exact (bounds n hn).not_gt (hk.trans (Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 k) (hm.trans_le (increases mn))))

end OrdinalRay.OrdinalModel

#print axioms OrdinalRay.OrdinalModel.cofinal_exponents
#print axioms OrdinalRay.OrdinalModel.omega_powers_cofinal
