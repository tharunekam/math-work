prelude
import Init
import PriceProduct
import WitegRefinedTagMass

namespace WitegRow5849
open WitegPruneArithmetic WitegTagCancellation WitegRefinedPrices

theorem ceiling_value (p : Nat) : (WitegPruneArithmetic.ceiling p).value = cap p :=
  Rat.mkRat_eq_div _ _

theorem terminalProduct_eq (L : Nat) (ps : List Nat) (r : Rat) :
    terminalProduct L ps r = r * product cap (ps.filter (fun p => decide (L≤p))) :=
  terminalProduct_combine cap (product cap) rfl (fun _ _ => rfl) ceiling_value L ps r

theorem level_price (l : Level) (hl : l ∈ WitegPruneRow5849.levels) :
    l.price.value =
      mkRat (runtimeConfig WitegPruneRow5849.cfg).base.num (runtimeConfig WitegPruneRow5849.cfg).base.den *
      mkRat (runtimeConfig WitegPruneRow5849.cfg).tailCap.num (runtimeConfig WitegPruneRow5849.cfg).tailCap.den *
      product cap (WitegPruneRow5849.cfg.terminals.filter (fun p => decide (2^l.exponent ≤ p))) := by
  have fixed := runtime_value (h := WitegPruneRow5849.cfg) (by decide +kernel) (by decide +kernel)
    WitegHeaderCases.fixed_5849.1
  exact ((price_terminal_value WitegPruneRow5849.checked.1 WitegPruneRow5849.checked.2.2.1 hl).trans
    (terminalProduct_eq _ _ _)).trans (congrArg (·*product cap
      (WitegPruneRow5849.cfg.terminals.filter (fun p => decide (2^l.exponent≤p)))) fixed)

#print axioms level_price
end WitegRow5849
