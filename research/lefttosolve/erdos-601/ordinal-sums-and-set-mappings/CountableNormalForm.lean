import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Cardinal.Aleph

/-! A normal-form induction principle for countable limit ordinals. -/

namespace OrdinalRay

open Ordinal Order
open scoped Cardinal

/-- A class containing zero and all nonzero countable powers of omega, and
closed under finite ordered sums, contains every countable left multiple of omega. -/
theorem countable_omega_multiple_of_add_opow (P : Ordinal.{0} → Prop)
    (zero : P 0) (append : ∀ α β, P α → P β → P (α + β))
    (power : ∀ δ : Ordinal.{0}, δ.card ≤ Cardinal.aleph0 → δ ≠ 0 → P (ω ^ δ))
    (β : Ordinal.{0}) (countable : β.card ≤ Cardinal.aleph0) : P (ω * β) := by
  have scaled (α : Ordinal) (h : P α) (n : ℕ) : P (α * (n : Ordinal)) := by
    induction n with
    | zero => simpa using zero
    | succ n ih =>
      simp only [Nat.cast_succ, mul_add, mul_one]
      exact append _ _ ih h
  let terms := Ordinal.CNF ω β
  let eval (L : List (Ordinal × Ordinal)) := L.foldr (fun p x => ω ^ p.1 * p.2 + x) 0
  have val : eval terms = β := Ordinal.CNF.foldr _ _
  have all (L : List (Ordinal × Ordinal)) (members : ∀ p ∈ L, p ∈ terms) :
      P (ω * eval L) := by
    induction L with
    | nil => simpa [eval] using zero
    | cons p tail ih =>
      have hp : p ∈ Ordinal.CNF ω β := members p (List.mem_cons_self ..)
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Ordinal.CNF.snd_lt Ordinal.one_lt_omega0 hp)
      have exp_le : p.1 ≤ β := (Ordinal.CNF.fst_le_log hp).trans (Ordinal.log_le_self ω β)
      have exp_card := (Ordinal.card_le_card exp_le).trans countable
      have shift_card : (1+p.1).card ≤ Cardinal.aleph0 := by
        rw [Ordinal.card_add, Ordinal.card_one]
        calc
          1 + p.1.card ≤ Cardinal.aleph0 + Cardinal.aleph0 :=
            add_le_add Cardinal.one_le_aleph0 exp_card
          _ = Cardinal.aleph0 := by simp
      have nz : 1 + p.1 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_self_add : 1 ≤ 1 + p.1))
      have block := scaled _ (power _ shift_card nz) n
      have remainder := ih (fun t ht => members t (List.mem_cons_of_mem _ ht))
      have eq : ω * eval (p :: tail) = ω ^ (1 + p.1) * (n : Ordinal) + ω * eval tail := by
        change ω * (ω ^ p.1 * p.2 + eval tail) = _
        rw [mul_add, ← mul_assoc, Ordinal.opow_one_add, hn]
      rw [eq]
      exact append _ _ block remainder
  rw [← val]
  exact all terms (fun _ h => h)

theorem countable_limit_of_add_opow (P : Ordinal.{0} → Prop)
    (zero : P 0) (append : ∀ α β, P α → P β → P (α + β))
    (power : ∀ δ : Ordinal.{0}, δ.card ≤ Cardinal.aleph0 → δ ≠ 0 → P (ω ^ δ))
    (α : Ordinal.{0}) (limit : IsSuccLimit α) (countable : α.card ≤ Cardinal.aleph0) : P α := by
  obtain ⟨β, rfl⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp limit.isSuccPrelimit
  exact countable_omega_multiple_of_add_opow P zero append power β
    ((Ordinal.card_le_card (Ordinal.le_mul_right β Ordinal.omega0_pos)).trans countable)

end OrdinalRay

#print axioms OrdinalRay.countable_omega_multiple_of_add_opow
#print axioms OrdinalRay.countable_limit_of_add_opow
