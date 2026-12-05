import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-! The local parity pattern of Giraud's (5,4) construction, as described
in A. Sidorenko, *On Turán numbers of the complete 4-graphs*, §2. -/

namespace FleetHelpers.GiraudLocal

/-- Colors come first. Cells are unordered pairs in the order ab, ac, ad,
bc, bd, cd. Only cells across two color classes affect a balanced four-set. -/
def missing4 (a b c d ab ac ad bc bd cd : Bool) : Bool :=
  (a == b && a == c && a == d) ||
  (a == b && c == d && a != c && !(ac ^^ ad ^^ bc ^^ bd)) ||
  (a == c && b == d && a != b && !(ab ^^ ad ^^ bc ^^ cd)) ||
  (a == d && b == c && a != b && !(ab ^^ ac ^^ bd ^^ cd))

/-- A mask's first four slots are colors; its last six slots are pair cells. -/
def local4 (u : Fin 10 → Bool) : Bool :=
  missing4 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) (u 9)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- For any labeling of five vertices and their ten unordered pairs, one
of the five four-element subsets belongs to the covering construction. -/
theorem cover5 (a b c d e : Bool) : ∀ ab ac ad ae bc bd be cd ce de : Bool,
    missing4 a b c d ab ac ad bc bd cd = true ∨
    missing4 a b c e ab ac ae bc be ce = true ∨
    missing4 a b d e ab ad ae bd be de = true ∨
    missing4 a c d e ac ad ae cd ce de = true ∨
    missing4 b c d e bc bd be cd ce de = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide +kernel

/-- Exactly 320 of the 1024 equally likely local labelings are missing. -/
theorem missing_count :
    ((Finset.univ : Finset (Fin 10 → Bool)).filter (fun u => local4 u = true)).card = 320 := by
  decide +kernel

/-- The complementary clique-free hypergraph accepts the remaining 704 labelings. -/
theorem edge_count :
    ((Finset.univ : Finset (Fin 10 → Bool)).filter (fun u => local4 u = false)).card = 704 := by
  decide +kernel

end FleetHelpers.GiraudLocal
