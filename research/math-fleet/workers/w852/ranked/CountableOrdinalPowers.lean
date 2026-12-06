import OrdinalProductModel
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Cardinal.Aleph

/-! Tree presentations for omega to each nonzero countable ordinal exponent. -/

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
    fun n => ⟨(zero_le (g n)).trans_lt ((lt_succ _).trans_le (seen n)), below n⟩, ?_⟩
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
  exact (bounds n hn).not_gt (hk.trans (Ordinal.omega0_opow_mul_nat_lt (hm.trans_le (increases mn)) k))

/-- A nonzero countable exponent admits a presentation that can itself serve
as a branch at higher countable limit stages. -/
theorem countable_power_model (δ : Ordinal.{0}) (countable : δ.card ≤ Cardinal.aleph0)
    (nonzero : δ ≠ 0) : Nonempty (OrdinalModel (ω ^ δ)) := by
  classical
  induction δ using Ordinal.limitRecOn with
  | zero => exact (nonzero rfl).elim
  | add_one γ ih =>
    by_cases hz : γ = 0
    · subst γ
      simpa using (show Nonempty (OrdinalModel ω) from ⟨omegaModel⟩)
    · have smaller : γ.card ≤ Cardinal.aleph0 :=
        (Ordinal.card_le_card ((lt_succ γ).le : γ ≤ γ+1)).trans countable
      obtain ⟨P⟩ := ih smaller hz
      simpa only [Ordinal.opow_add_one] using (show Nonempty (OrdinalModel (ω ^ γ * ω)) from ⟨P.timesOmega⟩)
  | limit δ hl ih =>
    obtain ⟨f, inc, inside, cofinality⟩ := cofinal_exponents δ hl countable
    have smaller (n : ℕ) : (f n).card ≤ Cardinal.aleph0 :=
      (Ordinal.card_le_card (inside n).2.le).trans countable
    let P (n : ℕ) := (ih (f n) (inside n).2 (smaller n) (inside n).1.ne').some
    exact ⟨cofinal (fun n => ω ^ f n) P
      (fun n => Ordinal.opow_le_opow_right Ordinal.omega0_pos (inside n).2.le)
      (omega_powers_cofinal nonzero f inc cofinality)⟩

theorem at_omega_pow_countable (δ : Ordinal.{0}) (countable : δ.card ≤ Cardinal.aleph0)
    (nonzero : δ ≠ 0) : Erdos601.HasPathOrIndepSetOfType.{0} (ω ^ δ) :=
  (countable_power_model δ countable nonzero).some.partition

end OrdinalRay.OrdinalModel

#print axioms OrdinalRay.OrdinalModel.cofinal_exponents
#print axioms OrdinalRay.OrdinalModel.omega_powers_cofinal
#print axioms OrdinalRay.OrdinalModel.countable_power_model
#print axioms OrdinalRay.OrdinalModel.at_omega_pow_countable
