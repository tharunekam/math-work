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

private theorem pattern3 : ∀ ad ae bd be cd ce : Bool,
    missing4 false false false true false false ad false bd cd = true ∨
    missing4 false false false true false false ae false be ce = true ∨
    missing4 false false true true false ad ae bd be false = true ∨
    missing4 false false true true false ad ae cd ce false = true ∨
    missing4 false false true true false bd be cd ce false = true := by decide +kernel

private theorem pattern5 : ∀ ac ae bc be cd de : Bool,
    missing4 false false true false false ac false bc false cd = true ∨
    missing4 false false true true false ac ae bc be false = true ∨
    missing4 false false false true false false ae false be de = true ∨
    missing4 false true false true ac false ae cd false de = true ∨
    missing4 false true false true bc false be cd false de = true := by decide +kernel

private theorem pattern6 : ∀ ac ad bc bd ce de : Bool,
    missing4 false false true true false ac ad bc bd false = true ∨
    missing4 false false true false false ac false bc false ce = true ∨
    missing4 false false true false false ad false bd false de = true ∨
    missing4 false true true false ac ad false false ce de = true ∨
    missing4 false true true false bc bd false false ce de = true := by decide +kernel

private theorem pattern7 : ∀ ac ad ae bc bd be : Bool,
    missing4 false false true true false ac ad bc bd false = true ∨
    missing4 false false true true false ac ae bc be false = true ∨
    missing4 false false true true false ad ae bd be false = true ∨
    missing4 false true true true ac ad ae false false false = true ∨
    missing4 false true true true bc bd be false false false = true := by decide +kernel

private theorem pattern9 : ∀ ab ae bc bd ce de : Bool,
    missing4 false true false false ab false false bc bd false = true ∨
    missing4 false true false true ab false ae bc false ce = true ∨
    missing4 false true false true ab false ae bd false de = true ∨
    missing4 false false false true false false ae false ce de = true ∨
    missing4 true false false true bc bd false false ce de = true := by decide +kernel

private theorem pattern10 : ∀ ab ad bc be cd de : Bool,
    missing4 false true false true ab false ad bc false cd = true ∨
    missing4 false true false false ab false false bc be false = true ∨
    missing4 false true true false ab ad false false be de = true ∨
    missing4 false false true false false ad false cd false de = true ∨
    missing4 true false true false bc false be cd false de = true := by decide +kernel

private theorem pattern11 : ∀ ab ad ae bc cd ce : Bool,
    missing4 false true false true ab false ad bc false cd = true ∨
    missing4 false true false true ab false ae bc false ce = true ∨
    missing4 false true true true ab ad ae false false false = true ∨
    missing4 false false true true false ad ae cd ce false = true ∨
    missing4 true false true true bc false false cd ce false = true := by decide +kernel

private theorem pattern12 : ∀ ab ac bd be cd ce : Bool,
    missing4 false true true false ab ac false false bd cd = true ∨
    missing4 false true true false ab ac false false be ce = true ∨
    missing4 false true false false ab false false bd be false = true ∨
    missing4 false true false false ac false false cd ce false = true ∨
    missing4 true true false false false bd be cd ce false = true := by decide +kernel

private theorem pattern13 : ∀ ab ac ae bd cd de : Bool,
    missing4 false true true false ab ac false false bd cd = true ∨
    missing4 false true true true ab ac ae false false false = true ∨
    missing4 false true false true ab false ae bd false de = true ∨
    missing4 false true false true ac false ae cd false de = true ∨
    missing4 true true false true false bd false cd false de = true := by decide +kernel

private theorem pattern14 : ∀ ab ac ad be ce de : Bool,
    missing4 false true true true ab ac ad false false false = true ∨
    missing4 false true true false ab ac false false be ce = true ∨
    missing4 false true true false ab ad false false be de = true ∨
    missing4 false true true false ac ad false false ce de = true ∨
    missing4 true true true false false false be false ce de = true := by decide +kernel

/-- For any labeling of five vertices and their ten unordered pairs, one
of the five four-element subsets belongs to the covering construction. -/
theorem cover5 (a b c d e : Bool) : ∀ ab ac ad ae bc bd be cd ce de : Bool,
    missing4 a b c d ab ac ad bc bd cd = true ∨
    missing4 a b c e ab ac ae bc be ce = true ∨
    missing4 a b d e ab ad ae bd be de = true ∨
    missing4 a c d e ac ad ae cd ce de = true ∨
    missing4 b c d e bc bd be cd ce de = true := by
  intro ab ac ad ae bc bd be cd ce de
  cases a <;> cases b <;> cases c <;> cases d <;> cases e
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact pattern3 ad ae bd be cd ce
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact pattern5 ac ae bc be cd de
  · exact pattern6 ac ad bc bd ce de
  · exact pattern7 ac ad ae bc bd be
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact pattern9 ab ae bc bd ce de
  · exact pattern10 ab ad bc be cd de
  · exact pattern11 ab ad ae bc cd ce
  · exact pattern12 ab ac bd be cd ce
  · exact pattern13 ab ac ae bd cd de
  · exact pattern14 ab ac ad be ce de
  · exact Or.inr (Or.inr (Or.inr (Or.inr (rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (rfl))))
  · exact pattern14 ab ac ad be ce de
  · exact pattern13 ab ac ae bd cd de
  · exact pattern12 ab ac bd be cd ce
  · exact pattern11 ab ad ae bc cd ce
  · exact pattern10 ab ad bc be cd de
  · exact pattern9 ab ae bc bd ce de
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact pattern7 ac ad ae bc bd be
  · exact pattern6 ac ad bc bd ce de
  · exact pattern5 ac ae bc be cd de
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact pattern3 ad ae bd be cd ce
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Exactly 320 of the 1024 equally likely local labelings are missing. -/
theorem missing_count :
    ((Finset.univ : Finset (Fin 10 → Bool)).filter (fun u => local4 u = true)).card = 320 := by
  decide +kernel

/-- The complementary clique-free hypergraph accepts the remaining 704 labelings. -/
theorem edge_count :
    ((Finset.univ : Finset (Fin 10 → Bool)).filter (fun u => local4 u = false)).card = 704 := by
  decide +kernel

end FleetHelpers.GiraudLocal
