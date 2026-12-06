import CountableOrdinalPowers
import FiniteOrdinalPlan
import Mathlib.SetTheory.Ordinal.CantorNormalForm

/-! The registered path-or-independent-set property on every countable limit ordinal. -/

namespace OrdinalRay

open Ordinal Order
open scoped Cardinal

/-- Left multiplication by omega makes every exponent in Cantor normal form
positive. Its finite list of natural-number coefficients therefore gives
finitely many requests for nonzero countable powers of omega. -/
theorem countable_block_plan (β : Ordinal.{0}) (countable : β.card ≤ Cardinal.aleph0) :
    Nonempty (OrdinalPlan (ω*β)) := by
  classical
  let terms := Ordinal.CNF ω β
  let eval (L : List (Ordinal × Ordinal)) := L.foldr (fun p x => ω ^ p.1 * p.2 + x) 0
  have val : eval terms = β := Ordinal.CNF.foldr _ _
  have all (L : List (Ordinal × Ordinal)) (members : ∀ p ∈ L, p ∈ terms) :
      Nonempty (OrdinalPlan (ω * eval L)) := by
    induction L with
    | nil =>
      simpa [eval] using (show Nonempty (OrdinalPlan 0) from ⟨OrdinalPlan.zero⟩)
    | cons p tail ih =>
      have hp : p ∈ Ordinal.CNF ω β := members p (List.mem_cons_self ..)
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Ordinal.CNF.snd_lt Ordinal.one_lt_omega0 hp)
      have exp_le : p.1 ≤ β := (Ordinal.CNF.fst_le_log hp).trans (Ordinal.log_le_self ω β)
      have exp_card : p.1.card ≤ Cardinal.aleph0 := (Ordinal.card_le_card exp_le).trans countable
      have shift_card : (1+p.1).card ≤ Cardinal.aleph0 := by
        rw [Ordinal.card_add, Ordinal.card_one]
        calc
          1 + p.1.card ≤ Cardinal.aleph0 + Cardinal.aleph0 :=
            add_le_add Cardinal.one_le_aleph0 exp_card
          _ = Cardinal.aleph0 := by simp
      have nz : 1 + p.1 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_self_add : 1 ≤ 1 + p.1))
      obtain ⟨P⟩ := OrdinalModel.countable_power_model (1+p.1) shift_card nz
      obtain ⟨block⟩ := (OrdinalPlan.singleton P).nat_multiple n
      obtain ⟨remainder⟩ := ih (fun t ht => members t (List.mem_cons_of_mem _ ht))
      have eq : ω * eval (p :: tail) = ω ^ (1 + p.1) * (n : Ordinal) + ω * eval tail := by
        change ω * (ω ^ p.1 * p.2 + eval tail) = _
        rw [mul_add, ← mul_assoc, Ordinal.opow_one_add]
        rw [hn]
      rw [eq]
      exact ⟨block.add remainder⟩
  rw [← val]
  exact all terms (fun _ h => h)

/-- Every countable limit ordinal satisfies the original graph-theoretic
partition property for unrestricted simple graphs. -/
theorem at_countable_limit (α : Ordinal.{0}) (limit : IsSuccLimit α)
    (countable : α.card ≤ Cardinal.aleph0) : Erdos601.HasPathOrIndepSetOfType.{0} α := by
  obtain ⟨β, rfl⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp limit.isSuccPrelimit
  have cβ : β.card ≤ Cardinal.aleph0 :=
    (Ordinal.card_le_card (Ordinal.le_mul_right β Ordinal.omega0_pos)).trans countable
  exact (countable_block_plan β cβ).some.partition

end OrdinalRay

#print axioms OrdinalRay.countable_block_plan
#print axioms OrdinalRay.at_countable_limit
