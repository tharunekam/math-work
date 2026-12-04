/- SPDX-License-Identifier: Apache-2.0
Nested thinnings retain the earlier games' prefixes at their common
physical Builder option. The terminal types, observations and strategies
may all differ between the games.
-/
import W19DiagonalTable
namespace W19SimultaneousTables
open W19GamePrediction W19DiagonalTable

def Predicts {A C : Type} (t : ℕ → LabelledGame A) (P : A → Prop)
    (q : ℕ → A → C) (u : ℕ → C) (f horizon : ℕ → ℕ) : Prop :=
  ∀ n, ((t (f n)).score (matchPrefix P q u (horizon n))).outcome f true

/-- The earlier horizon at the same physical move is H(g n). Any length
bounded by that value is forced on the further subsequence. -/
theorem transport {A C : Type} {t : ℕ → LabelledGame A} {P : A → Prop}
    {q : ℕ → A → C} {u : ℕ → C} {f H : ℕ → ℕ} (win : Predicts t P q u f H)
    (g : ℕ → ℕ) (hg : StrictMono g) (K : ℕ → ℕ) (le : ∀ n,K n ≤ H (g n)) :
    Predicts t P q u (f ∘ g) K := by
  intro n
  have won := PairGame.outcomeSubsequence _ f g hg true (win (g n))
  exact LabelledGame.outcomeTrue_mono _ (fun x h => ⟨h.1,fun i hi => h.2 i (hi.trans_le (le n))⟩) _ won

/-- A single numerical Builder choice serves all live games in any finite
family. Each game has its own terminal label type and its own infinite
table. The nth choice forces the first n entries simultaneously. -/
theorem family {I : Type} {A C : I → Type} [∀ i,Finite (C i)] [∀ i,Inhabited (C i)]
    (exposed : Finset I) (t : (i : I) → ℕ → LabelledGame (A i)) (P : (i : I) → A i → Prop)
    (q : (i : I) → ℕ → A i → C i) (f : ℕ → ℕ)
    (live : ∀ i ∈ exposed, ((LabelledGame.builder (t i)).score (P i)).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧
      ∀ i∈exposed, ∃ u : ℕ → C i, Predicts (t i) (P i) (q i) u (f ∘ g) id := by
  classical
  induction exposed using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i s fresh ih =>
    obtain ⟨g,hg,prev⟩ := ih (fun j hj => live j (Finset.mem_insert_of_mem hj))
    have now := PairGame.outcomeSubsequence _ f g hg true (live i (Finset.mem_insert_self _ _))
    obtain ⟨h,u,hh,new,_⟩ := diagonal (t i) (P i) (q i) (f ∘ g) now
      (fun z : Empty => z.elim) (fun z => z.elim)
    refine ⟨g ∘ h,hg.comp hh,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|old
    · exact ⟨u,new⟩
    · obtain ⟨v,hv⟩ := prev j old
      exact ⟨v,transport hv h hh id hh.id_le⟩

/-- An arbitrary prescribed numerical horizon per game and per option can
be met by spacing the final common subsequence more widely. All previously
winning extra residuals stay winning, with no finiteness hypothesis on
their index type. -/
theorem prescribed {I J : Type} {A C : I → Type} [∀ i,Finite (C i)] [∀ i,Inhabited (C i)]
    (exposed : Finset I) (t : (i : I) → ℕ → LabelledGame (A i)) (P : (i : I) → A i → Prop)
    (q : (i : I) → ℕ → A i → C i) (K : I → ℕ → ℕ) (f : ℕ → ℕ)
    (live : ∀ i ∈ exposed, ((LabelledGame.builder (t i)).score (P i)).outcome f true)
    (other : J → PairGame) (keep : ∀ j,(other j).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧
      (∀ i∈exposed, ∃ u : ℕ → C i, Predicts (t i) (P i) (q i) u (f ∘ g) (K i)) ∧
      ∀ j,(other j).outcome (f ∘ g) true := by
  classical
  obtain ⟨g,hg,win⟩ := family exposed t P q f live
  let top (n : ℕ) := exposed.sup (fun i => K i n)
  let h : ℕ → ℕ := Nat.rec (top 0) (fun n prev => max (top (n+1)) (prev+1))
  have inc : StrictMono h := strictMono_nat_of_lt_succ fun n =>
    (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have bound (n : ℕ) : top n ≤ h n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _
  refine ⟨g ∘ h,hg.comp inc,?_,fun j => PairGame.outcomeSubsequence _ _ _ (hg.comp inc) true (keep j)⟩
  intro i hi
  obtain ⟨u,hu⟩ := win i hi
  exact ⟨u,transport hu h inc (K i) (fun n => (Finset.le_sup (f:=fun j => K j n) hi).trans (bound n))⟩

/-- Three live exposed Builder games may have different observation and
return types. At every one of the common physical options, all three
required prefix wins hold on exactly the same continuing sequence. -/
theorem three {J : Type} {A C : Fin 3 → Type} [∀ i,Finite (C i)] [∀ i,Inhabited (C i)]
    (t : (i : Fin 3) → ℕ → LabelledGame (A i)) (P : (i : Fin 3) → A i → Prop)
    (q : (i : Fin 3) → ℕ → A i → C i) (K : Fin 3 → ℕ → ℕ) (f : ℕ → ℕ)
    (live : ∀ i, ((LabelledGame.builder (t i)).score (P i)).outcome f true)
    (other : J → PairGame) (keep : ∀ j,(other j).outcome f true) :
    ∃ (g : ℕ → ℕ) (u : (i : Fin 3) → ℕ → C i), StrictMono g ∧
      (∀ n i, ((t i (f (g n))).score (matchPrefix (P i) (q i) (u i) (K i n))).outcome (f ∘ g) true) ∧
      ∀ j,(other j).outcome (f ∘ g) true := by
  obtain ⟨g,hg,w,remain⟩ := prescribed Finset.univ t P q K f (fun i _ => live i) other keep
  choose u hu using fun i => w i (Finset.mem_univ i)
  exact ⟨g,u,hg,fun n i => hu i n,remain⟩

end W19SimultaneousTables
