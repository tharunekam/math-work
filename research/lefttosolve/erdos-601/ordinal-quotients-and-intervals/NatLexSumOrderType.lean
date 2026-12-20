import OrdinalRankRange
import NatLexCofinalSum
import CofinalOrdinalSum

namespace OrdinalRay

open Ordinal

universe u

/-- The order type of a countable dependent lexicographic sum is the
supremum of its finite, ordered prefix sums. Empty rows are allowed. -/
theorem nat_lex_sum_type {X : ℕ → Type u} (r : ∀ n, X n → X n → Prop)
    [∀ n, IsWellOrder (X n) (r n)] :
    @Ordinal.type (Σ n, X n) (Sigma.Lex (· < ·) r) (nat_sigma_lex_well_order r) =
      ⨆ n, ordinal_prefix_sum (fun i => Ordinal.type (r i)) n := by
  let : IsWellOrder (Σ n, X n) (Sigma.Lex (· < ·) r) := nat_sigma_lex_well_order r
  let P := ordinal_prefix_sum (fun i => Ordinal.type (r i))
  have step (n : ℕ) : P (n+1) = P n + Ordinal.type (r n) := rfl
  have mono : Monotone P := monotone_nat_of_le_succ fun n => by
    rw [step]
    exact le_self_add
  let rank (x : (Σ n, X n)) := P x.1 + Ordinal.typein (r x.1) x.2
  have before (i : ℕ) (x : X i) : rank ⟨i,x⟩ < P (i+1) := by
    rw [step]
    exact add_lt_add_right (Ordinal.typein_lt_type (r i) x) _
  apply type_eq_of_rank_range _ _ rank
  · rintro ⟨i, x⟩ ⟨j, y⟩ edge
    cases edge with
    | left _ _ ij =>
      exact (before i x).trans_le ((mono (Nat.succ_le_of_lt ij)).trans
        (show P j ≤ rank ⟨j,y⟩ from le_self_add))
    | right _ _ xy =>
      exact add_lt_add_right ((Ordinal.typein_lt_typein _).mpr xy) _
  · rintro ⟨i,x⟩
    exact (before i x).trans_le (Ordinal.le_iSup P (i+1))
  · intro a ha
    have covered : ∃ n, a < P n := by
      by_contra missing
      exact ha.not_ge (ciSup_le fun n => le_of_not_gt fun lt => missing ⟨n, lt⟩)
    obtain ⟨n, hn⟩ := covered
    induction n with
    | zero => exact (not_lt_of_ge (show 0 ≤ a from bot_le) hn).elim
    | succ n ih =>
      by_cases earlier : a < P n
      · exact ih earlier
      · have start : P n ≤ a := le_of_not_gt earlier
        have gap : a - P n < Ordinal.type (r n) :=
          (Ordinal.sub_lt_of_le start).mpr ((step n) ▸ hn)
        obtain ⟨x, hx⟩ := Ordinal.typein_surj (r n) gap
        refine ⟨⟨n,x⟩, ?_⟩
        change P n + Ordinal.typein (r n) x = a
        rw [hx, Ordinal.add_sub_cancel_of_le start]

end OrdinalRay

#print axioms OrdinalRay.nat_lex_sum_type
