import AdjacentAssembly
import DigitCover

namespace Erdos142Interval90.AdjacentHalves.PackedForest
open FourTermInterval FourTermInterval.AffineCover FourTermInterval.Extrema
open FourTermInterval.AffineCover.DigitCover

/-- Cache the geometric sum once for every prefix using the same dual. -/
structure Dual where
  denominator : Nat
  code : Nat
  charge : Nat
  rows : Weighted 90 bounds
  verified : weightSum rows < base ∧ codeSum rows = code ∧ cost (expanded rows) = charge

def Dual.check (dual : Dual) (yes no : List Nat) : Bool :=
  decide (dual.charge +
    mass (List.range' 0 90) (fun i => if no.contains i then 0 else dual.denominator - digit dual.code i) <
    dual.denominator * 41 +
    mass (List.range' 0 90) (fun i => if yes.contains i then digit dual.code i - dual.denominator else 0))

theorem Dual.sound (dual : Dual) {yes no : List Nat} (good : dual.check yes no = true) :
    ConditionalBranch bounds 90 40 yes no := by
  apply DigitCover.checked (d := dual.denominator) (z := dual.code) dual.rows
  simp only [checkPacked, decide_eq_true_eq]
  refine ⟨dual.verified.1, dual.verified.2.1, ?_⟩
  rw [dual.verified.2.2]
  exact of_decide_eq_true good

inductive Tree where
  | leaf (dual : Dual)
  | split (site : Nat) (selected rejected : Tree)

def check : Tree → List Nat → List Nat → Bool
  | .leaf dual, yes, no => dual.check yes no
  | .split site selected rejected, yes, no =>
    check selected (site :: yes) no && check rejected yes (site :: no)

theorem sound (tree : Tree) (yes no : List Nat) (good : check tree yes no = true) :
    ConditionalBranch bounds 90 40 yes no := by
  induction tree generalizing yes no with
  | leaf dual => exact dual.sound good
  | split site selected rejected selectedSound rejectedSound =>
    simp only [check, Bool.and_eq_true] at good
    exact branch_split site
      (selectedSound (site :: yes) no good.1)
      (rejectedSound yes (site :: no) good.2)

def accepts (tree : Tree) (mask : Nat) : Bool :=
  check tree (sites mask true) (sites mask false)

theorem family {tree : Tree} {words : List Nat}
    (good : words.all (accepts tree) = true) : Family words := by
  intro selection bank free member
  have checked := List.all_eq_true.mp good (mask selection 0 45) member
  exact sound tree _ _ checked bank selection free
    (fun _ present => on_sites rfl present)
    (fun _ absent => on_sites rfl absent)

end Erdos142Interval90.AdjacentHalves.PackedForest
