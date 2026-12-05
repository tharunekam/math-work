module
prelude
public import DepthFifteen
public import FrontierBitset
public import FrontierSearch
public import RootedCubicBridge

@[expose] public section
namespace Erdos41.Optimal15Rooted

abbrev origin := DepthFifteen.row
abbrev reversed := origin.reverse

def attains (xs : List Nat) (k p q tight : Nat) : Prop :=
  xs.length = k ∧ (origin++xs).Pairwise (· < ·) ∧
  PrefixTransplant.B3 (fun a => a ∈ origin++xs) ∧
  (∀ i : Fin (15+k), q*((origin++xs)[i.val]?.getD 0) ≤ p*(i.val+1)^3) ∧
  0<tight ∧ tight≤15+k ∧ q*((origin++xs)[tight-1]?.getD 0)=p*tight^3

def lower (k p q : Nat) : Prop :=
  ∀ xs : List Nat, xs.length=k → (origin++xs).Pairwise (· < ·) →
    PrefixTransplant.B3 (fun a => a ∈ origin++xs) →
    ∃ i : Fin k, p*(15+i.val+1)^3 ≤ q*(xs[i.val]?.getD 0)

theorem lower_of_empty (k p q : Nat) (positive : 0<q)
    (empty : FrontierSearch.empty FrontierBitset.blocked (fun i => (p*i^3-1)/q) k 15 reversed=true) :
    lower k p q := by
  intro xs hl inc hb
  apply RootedCubicBridge.exists_large (p:=p) (q:=q) (depth:=15) positive reversed xs _ hl
    (by simpa using inc) (by simpa using hb)
  intro P hP hr hx fit
  exact FrontierSearch.refutes FrontierBitset.blocked (FrontierBitset.blocked_excludes hP)
    (fun i => (p*i^3-1)/q) k 15 reversed xs empty hr hx hl fit

end Erdos41.Optimal15Rooted
#print axioms Erdos41.Optimal15Rooted.lower_of_empty
