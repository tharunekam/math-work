prelude
import WitegForest
import WitegFractionRat

/-! Rational value of the executable terminal multiplier. Only donors above
the current lower bound contribute a factor. -/
namespace WitegForest

private def priced (L : Nat) (ps : List Nat) : List Fraction :=
  (ps.filter (fun p => decide (L ≤ p))).map ceiling

private theorem terminal_fold (L : Nat) (hL : 2 ≤ L) (ps : List Nat) (start : Fraction)
    (pos : 0 < start.den) :
    let out := ps.foldl (fun acc p => if L ≤ p then acc.mul (ceiling p) else acc) start
    0 < out.den ∧ Fraction.value out = Fraction.value start * Fraction.ratProduct (priced L ps) := by
  induction ps generalizing start with
  | nil => simp [priced,Fraction.ratProduct,pos,Rat.mul_one]
  | cons p ps ih =>
    by_cases hp : L ≤ p
    · have pd : 0 < (ceiling p).den := by change 0 < p-1; omega
      have pnext := (Fraction.mul_rep (n := start.num) (d := start.den)
        (m := (ceiling p).num) (f := (ceiling p).den) ⟨pos,pos,rfl⟩ ⟨pd,pd,rfl⟩).stored_pos
      have next := ih (start.mul (ceiling p)) pnext
      simpa only [List.foldl_cons,if_pos hp,priced,List.filter_cons,decide_eq_true hp,
        if_true,List.map_cons,Fraction.ratProduct,Fraction.value_mul pos pd,Rat.mul_assoc] using next
    · simpa only [List.foldl_cons,if_neg hp,priced,List.filter_cons,decide_eq_false hp, reduceCtorEq, if_false] using ih start pos

theorem terminalCap_value (c : Config) {L : Nat} (hL : 2 ≤ L) (pos : 0 < c.tailCap.den) :
    0 < (terminalCap c L).den ∧ Fraction.value (terminalCap c L) =
      Fraction.value c.tailCap * Fraction.ratProduct
        ((c.terminals.filter (fun p => decide (L ≤ p))).map ceiling) :=
  terminal_fold L hL c.terminals c.tailCap pos

end WitegForest
