import FleetHelpers.OrderEleven
import FleetHelpers.AfterOrderThirteen
import FleetHelpers.PairDictionary
import FleetHelpers.TripleDictionary
import FleetHelpers.ThirteenRegisteredTransitions
import FleetHelpers.ThirteenTerminalRoster
import FleetHelpers.Predecessor174MaskInclusion
import FleetHelpers.Predecessor175MaskInclusion

namespace FleetHelpers.RegisteredOrdersThirteenToFifteen

open FleetHelpers.OrderThirteenAssembly FleetHelpers.PredecessorRosters12

/-- The two highest covered order-12 levels already determine the order-13 number. -/
theorem exact_thirteen (a : CoversLevel (n := 12) 135 r135) (b : CoversLevel (n := 12) 136 r136)
    (cap11 : Hypergraph.cliqueExtremalNumber 11 3 4 ≤ 102)
    (cap12 : Hypergraph.cliqueExtremalNumber 12 3 4 ≤ 136) :
    Hypergraph.cliqueExtremalNumber 13 3 4 = 174 :=
  exact_of_terminal (upper_parents a Predecessor175MaskInclusion.included135 b Predecessor175MaskInclusion.included136)
    ThirteenE175Classification.classified ThirteenE175Classification.terminal
    (PairDictionary.basis 12) (TripleDictionary.triple_rows_nodup 12) cap11 cap12

/-- Every extremal thirteen-vertex family reaches an indexed mask of the
actual terminal LP packet, with its genuine finite vertex permutation. -/
theorem classify_thirteen (a : CoversLevel (n := 12) 134 r134) (b : CoversLevel (n := 12) 135 r135)
    (c : CoversLevel (n := 12) 136 r136) (cap11 : Hypergraph.cliqueExtremalNumber 11 3 4 ≤ 102)
    (cap12 : Hypergraph.cliqueExtremalNumber 12 3 4 ≤ 136) :
    CoversLevel (n := 13) 174 PredecessorRosters13.mixed :=
  cover_of_listed (classification_parents a Predecessor174MaskInclusion.included134
    b Predecessor174MaskInclusion.included135 c Predecessor174MaskInclusion.included136)
    ThirteenE174Classification.classified ThirteenRegisteredTransitions.registered
    (PairDictionary.basis 12) (TripleDictionary.triple_rows_nodup 12) cap11 cap12

/-- Exact finite values obtained by composing the 12→13 predecessor census,
the 138-case 13→14 terminal census, and the final deletion inequality. -/
theorem exact_through_fifteen (a : CoversLevel (n := 12) 134 r134) (b : CoversLevel (n := 12) 135 r135)
    (c : CoversLevel (n := 12) 136 r136) (cap11 : Hypergraph.cliqueExtremalNumber 11 3 4 ≤ 102)
    (cap12 : Hypergraph.cliqueExtremalNumber 12 3 4 ≤ 136) :
    Hypergraph.cliqueExtremalNumber 13 3 4 = 174 ∧
    Hypergraph.cliqueExtremalNumber 14 3 4 = 220 ∧
    Hypergraph.cliqueExtremalNumber 15 3 4 = 275 := by
  have order13 := exact_thirteen b c cap11 cap12
  refine ⟨order13,AfterOrderThirteen.fourteen_fifteen order13.le
    (classify_thirteen a b c cap11 cap12) (PairDictionary.basis 13)
    (TripleDictionary.triple_rows_nodup 13) ?_⟩
  intro mask link member
  rw [ThirteenTerminalRoster.mixed_eq_terminal] at member
  exact Fourteen174Frontier.refute mask link member

/-- Using the registered smaller-order results eliminates both numeric ceiling hypotheses. -/
theorem of_order_twelve_levels (a : CoversLevel (n := 12) 134 r134)
    (b : CoversLevel (n := 12) 135 r135) (c : CoversLevel (n := 12) 136 r136) :
    Hypergraph.cliqueExtremalNumber 13 3 4 = 174 ∧
    Hypergraph.cliqueExtremalNumber 14 3 4 = 220 ∧
    Hypergraph.cliqueExtremalNumber 15 3 4 = 275 :=
  exact_through_fifteen a b c FleetHelpers.extremal_eleven_upper FleetHelpers.extremal_twelve.le

#print axioms of_order_twelve_levels
#print axioms exact_thirteen
#print axioms classify_thirteen
#print axioms exact_through_fifteen
end FleetHelpers.RegisteredOrdersThirteenToFifteen
