/- SPDX-License-Identifier: Apache-2.0
Unmarked graph payoffs for the actual ordinal root programs. A triangle-free
graph excludes outside at every positive finite height. A direction-free
edge win therefore has an inside-only win after one Boolean thinning.
-/
import W19OutsideTriangle
import W19FamilyReduction
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace W19OutsideGraph
open W19GamePrediction W19PlainFinish W19CursorTransfer W19ControlShape W19OutsideTriangle

def edge {X W : Type} (G : SimpleGraph W) (vertex : X → W) : Option (X × X × Bool) → Prop
  | none => False
  | some (x,y,_) => G.Adj (vertex x) (vertex y)

def direction {X : Type} : Option (X × X × Bool) → Bool
  | none => false
  | some (_,_,b) => b

def wins {X W : Type} (G : SimpleGraph W) (vertex : X → W) (b : Bool) (z : Option (X × X × Bool)) : Prop :=
  edge G vertex z ∧ direction z=b

/-- Applied to the identity map, this is the physical unmarked simple
graph payoff. An arbitrary map also covers relabeling by an ordinal carrier. -/
theorem outsideExclusion {d : ℕ} {W : Type} (G : SimpleGraph W) (free : G.CliqueFree 3)
    (vertex : Value (d+1) → W) (f : ℕ → ℕ) (hf : StrictMono f) (floor : ℕ) :
    ¬ PairTurn f (wins G vertex false) true (root d) (root d) floor := by
  intro live
  let game : Game d := ⟨f,hf,wins G vertex false,fun h => h.1,fun _ _ _ h => h.2⟩
  obtain ⟨x,y,z,xy,xz,yz⟩ := outsideTriangle game floor live
  have p : G.Adj (vertex x) (vertex y) := xy.1
  have q : G.Adj (vertex x) (vertex z) := xz.1
  have r : G.Adj (vertex y) (vertex z) := yz.1
  exact G.isIndepSet_neighborSet_of_triangleFree free (vertex x) p q r.ne r

/-- On a graph with no three-clique, any original unmarked edge win has
an inside-only win on a strict further subsequence. -/
theorem thinInside {d : ℕ} {W : Type} (G : SimpleGraph W) (free : G.CliqueFree 3)
    (vertex : Value (d+1) → W) (f : ℕ → ℕ) (hf : StrictMono f) (floor : ℕ)
    (win : PairTurn f (edge G vertex) true (root d) (root d) floor) :
    ∃ h : ℕ → ℕ, StrictMono h ∧ PairTurn (f∘h) (wins G vertex true) true (root d) (root d) floor := by
  let t := increasing ((root d).interleave (root d)) floor
  obtain ⟨h,hh,b,hb⟩ := W19FamilyReduction.chooseLabel t (edge G vertex) direction f win
  cases b with
  | false => exact (outsideExclusion G free vertex (f∘h) (hf.comp hh) floor hb).elim
  | true => exact ⟨h,hh,hb⟩

end W19OutsideGraph
