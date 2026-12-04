/- SPDX-License-Identifier: Apache-2.0
The common prefix length at a sparse Builder option may depend on every
earlier numerical option in the same subsequence. Earlier options are the
ordered smaller alternatives for this exposed choice.
-/
import W19SimultaneousTables
namespace W19EarlierOptionTables
open W19GamePrediction W19DiagonalTable W19SimultaneousTables

def earlier (f : ℕ → ℕ) (n : ℕ) := (List.range n).map f

/-- Select the next index after evaluating the requested length on the
ordered list of all smaller, already selected physical alternatives. -/
theorem space (f : ℕ → ℕ) (K : List ℕ → ℕ) :
    ∃ h : ℕ → ℕ, StrictMono h ∧ ∀ n,K (earlier (f ∘ h) n) ≤ h n := by
  let step (_ : ℕ) (z : ℕ × List ℕ) : ℕ × List ℕ :=
    let seen := z.2 ++ [f z.1]
    (max (z.1+1) (K seen),seen)
  let seq : ℕ → ℕ × List ℕ := Nat.rec (K [],[]) step
  let h (n : ℕ) := (seq n).1
  have history (n : ℕ) : (seq n).2=earlier (f ∘ h) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (seq n).2 ++ [f (h n)]=_
      rw [ih]
      simp [earlier,List.range_succ]
  refine ⟨h,strictMono_nat_of_lt_succ (fun n => (Nat.lt_succ_self _).trans_le (le_max_left _ _)),?_⟩
  intro n
  rw [← history]
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

/-- Each game can prescribe its own length as a function of the entire
ordered numerical prefix preceding the common move. All predictions and
the original live payoffs use the same continuing Builder sequence. -/
theorem jointly {I J : Type} {A C : I → Type} [∀ i,Finite (C i)] [∀ i,Inhabited (C i)]
    (exposed : Finset I) (t : (i : I) → ℕ → LabelledGame (A i)) (P : (i : I) → A i → Prop)
    (q : (i : I) → ℕ → A i → C i) (K : I → List ℕ → ℕ) (f : ℕ → ℕ)
    (live : ∀ i ∈ exposed, ((LabelledGame.builder (t i)).score (P i)).outcome f true)
    (other : J → PairGame) (keep : ∀ j,(other j).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧
      (∀ i∈exposed, ∃ u : ℕ → C i,
        Predicts (t i) (P i) (q i) u (f ∘ g) (fun n => K i (earlier (f ∘ g) n))) ∧
      ∀ j,(other j).outcome (f ∘ g) true := by
  classical
  obtain ⟨g,hg,win⟩ := family exposed t P q f live
  obtain ⟨h,hh,bound⟩ := space (f ∘ g) (fun seen => exposed.sup (fun i => K i seen))
  refine ⟨g ∘ h,hg.comp hh,?_,fun j => PairGame.outcomeSubsequence _ _ _ (hg.comp hh) true (keep j)⟩
  intro i hi
  obtain ⟨u,hu⟩ := win i hi
  exact ⟨u,transport hu h hh _ (fun n => (Finset.le_sup (f:=fun j => K j _) hi).trans (bound n))⟩
end W19EarlierOptionTables
