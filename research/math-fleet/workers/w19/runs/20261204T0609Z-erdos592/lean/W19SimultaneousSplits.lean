/- SPDX-License-Identifier: Apache-2.0
A single thinning realizes a designated winning game and all the exact,
eventually pairwise-distinct continuations at countably many splitting
Builder nodes. Each node has its own activation index.
-/
import W19CommonBuilderThin
namespace W19SimultaneousSplits
open Set Filter W19GamePrediction W19DivergingBuilder

structure Site {A C : Type} (P : A→Prop) (color : A→C) where
  kids : ℕ→LabelledGame A
  split : Split P color kids

def game {A C : Type} {P : A→Prop} {color : A→C} (s : Option (Site P color)) (m : ℕ) : PairGame :=
  match s with
  | none => .terminal True
  | some d => (d.kids m).score (fiber P color (d.split.observed m))

def different {A C : Type} {P : A→Prop} {color : A→C} (s : Option (Site P color)) (m j : ℕ) : Prop :=
  match s with
  | none => True
  | some d => d.split.observed m≠d.split.observed j

theorem all {A C : Type} {P : A→Prop} {color : A→C} (base : PairGame)
    (sites : ℕ→Option (Site P color)) (win : base.value) :
    ∃ g : ℕ→ℕ, StrictMono g ∧ base.outcome g true ∧
      ∀ i d,sites i=some d → ∀ n≥i,
        ((d.kids (g n)).score (fiber P color (d.split.observed (g n)))).outcome g true ∧
        ∀ j<n,d.split.observed (g n)≠d.split.observed (g j) := by
  let games : ℕ→PairGame
    | 0 => base
    | k+1 => game (sites (Nat.unpair k).1) (Nat.unpair k).2
  let U (i : ℕ) := {m | (game (sites i) m).value}
  let V (i j : ℕ) := {m | different (sites i) m j}
  have goodU (i : ℕ) : U i∈hyperfilter ℕ := by
    change ∀ᶠ m in hyperfilter ℕ,(game (sites i) m).value
    cases h : sites i with
    | none => exact Filter.Eventually.of_forall fun _ => trivial
    | some d => exact d.split.winning
  have goodV (i j : ℕ) : V i j∈hyperfilter ℕ := by
    change ∀ᶠ m in hyperfilter ℕ,different (sites i) m j
    cases h : sites i with
    | none => exact Filter.Eventually.of_forall fun _ => trivial
    | some d => exact d.split.leaves (d.split.observed j)
  obtain ⟨g,hg,plays,selected⟩ := W19CommonBuilderThin.select games U V goodU goodV
  refine ⟨g,hg,plays 0 win,?_⟩
  intro i d hi n hn
  obtain ⟨w,v⟩ := selected n i hn
  have w' : (game (sites i) (g n)).value := w
  have inv : games (Nat.pair i (g n)+1)=game (sites i) (g n) := by simp [games]
  have actual := plays (Nat.pair i (g n)+1) (inv.symm ▸ w')
  rw [inv,hi] at actual
  refine ⟨actual,?_⟩
  intro j hj
  simpa only [V,Set.mem_ofPred_eq,hi,different] using v j hj

end W19SimultaneousSplits
