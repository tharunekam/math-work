/- SPDX-License-Identifier: Apache-2.0
Adapted from Erdos591Proof.homogeneousLevels by @aliuyar1234, lines 521–554
of proofs/Erdos591.erdos_591.lean at lefttosolve2/open-math-agents commit
618a8ba165fb9d0097808c5bf546444d1790f289. The accepted proof handles Word Nat
as alphabet. This port applies its doubled-arity squareIndependent argument
to every countable, nonempty well-ordered omega-power alphabet, including
the singleton for the explicit shortlex relation.
-/
import W19OmegaRows
namespace W19HomogeneousWordLengths
open Ordinal Erdos591Proof W19OmegaRows
noncomputable section

/-- The physical length-then-lex order, defined also for a one-letter alphabet. -/
def Before {X : Type} [LinearOrder X] (u v : Word X) : Prop :=
  u.len<v.len ∨ ∃ h : u.len=v.len,h ▸ u.letters<v.letters

private theorem inhabitedTuple {X : Type} [Nonempty X] : ∀ n, Nonempty (Tuple X n)
  | 0 => ⟨PUnit.unit⟩
  | n+1 => ⟨toLex (Classical.choice ‹Nonempty X›,Classical.choice (inhabitedTuple n))⟩

theorem homogeneous {X : Type} [LinearOrder X] [WellFoundedLT X] [Countable X]
    [Nonempty X] {a : Ordinal.{0}} (hX : typeLT X=ω^a) (G : SimpleGraph (Word X))
    (hG : G.CliqueFree 3) : ∃ f : Word X → Word X,
      (∀ u v, Before u v → Before (f u) (f v)) ∧
      (∀ u, (f u).len=u.len+u.len) ∧
      ∀ u v, u.len=v.len → ¬G.Adj (f u) (f v) := by
  classical
  have layer (n : ℕ) : ∃ g : Tuple X n → Tuple X (n+n), StrictMono g ∧
      ∀ u v, ¬G.Adj ⟨n+n,g u⟩ ⟨n+n,g v⟩ := by
    let : Countable (Tuple X n) := Function.Injective.countable
      (f:=fun v : Tuple X n => (⟨n,v⟩ : Word X)) (by intro x y h; cases h; rfl)
    let := inhabitedTuple (X:=X) n
    let e (v : Tuple X (n+n)) : Word X := ⟨n+n,v⟩
    have free : (G.comap e).CliqueFree 3 := by
      intro t ht
      obtain ⟨i,j,k,hij,hik,hjk,_⟩ := SimpleGraph.is3Clique_iff.mp ht
      exact hG {e i,e j,e k} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij,hik,hjk⟩)
    apply squareIndependent (a:=a*(n : Ordinal)) _ _ (G.comap e) free
    · rw [tupleType,hX,opow_mul,opow_natCast]
    · rw [tupleType,tupleType,pow_add]
  choose g mono indep using layer
  let f (w : Word X) : Word X := ⟨w.len+w.len,g w.len w.letters⟩
  refine ⟨f,?_,fun _ => rfl,?_⟩
  · rintro ⟨n,u⟩ ⟨m,v⟩ (h|⟨he,h⟩)
    · exact Or.inl (Nat.add_lt_add h h)
    · change n=m at he
      subst m
      exact Or.inr ⟨rfl,mono n h⟩
  · rintro ⟨n,u⟩ ⟨m,v⟩ he
    change n=m at he
    subst m
    exact indep n u v

theorem ordered {X : Type} [LinearOrder X] [WellFoundedLT X] [Countable X]
    [Nonempty X] [Fact (2≤typeLT X)] {a : Ordinal.{0}} (hX : typeLT X=ω^a)
    (G : SimpleGraph (Word X)) (hG : G.CliqueFree 3) : ∃ e : Word X ↪o Word X,
      (∀ u,(e u).len=u.len+u.len) ∧ ∀ u v,u.len=v.len → ¬G.Adj (e u) (e v) := by
  obtain ⟨f,hf,len,ind⟩ := homogeneous hX G hG
  have mono : StrictMono f := fun u v h => (Word.lt_iff _ _).mpr (hf u v ((Word.lt_iff _ _).mp h))
  exact ⟨OrderEmbedding.ofStrictMono f mono,len,ind⟩

local instance : LinearOrder (Nest ℕ 2) := levelOrder 2
local instance : WellFoundedLT (Nest ℕ 2) := levelWF 2
local instance : Countable (Nest ℕ 2) := levelCountable 2
local instance : Nonempty (Nest ℕ 2) := levelNonempty 2
local instance : Fact (2 ≤ typeLT (Nest ℕ 2)) := levelFact 2
local instance : LinearOrder (Nest ℕ 3) := levelOrder 3

theorem height_three (G : SimpleGraph (Nest ℕ 3)) (hG : G.CliqueFree 3) :
    ∃ e : Nest ℕ 3 ↪o Nest ℕ 3, (∀ u : Nest ℕ 3,Word.len (e u)=Word.len u+Word.len u) ∧
    ∀ u v : Nest ℕ 3,Word.len u=Word.len v → ¬G.Adj (e u) (e v) := by
  exact ordered (X:=Nest ℕ 2) (level_type 2) G hG

end
end W19HomogeneousWordLengths
