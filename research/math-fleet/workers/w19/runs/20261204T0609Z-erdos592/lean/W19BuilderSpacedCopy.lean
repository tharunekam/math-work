/- SPDX-License-Identifier: Apache-2.0
Conditional passage from a full spaced family in the unmarked height-three
game to an independent full-order subset of the normalized graph.
-/
import W19HomogeneousWordLengths
import W19OutsideOrdinal
import W19SparseBuilderLoss
namespace W19BuilderSpacedCopy
open Ordinal Set W19OmegaRows W19OutsideOrdinal W19ControlShape W19CursorTransfer
open W19PlainFinish W19WeaveTokens W19SparseBuilderLoss W19MarkedCuts W19OutsideGraph
noncomputable section
local instance : LinearOrder (Nest ℕ 3) := levelOrder 3
local instance : WellFoundedLT (Nest ℕ 3) := levelWF 3
abbrev N := Nest ℕ 3
abbrev V := Value 3
def game (floor : ℕ) := increasing ((root 2).interleave (root 2)) floor
def phys (e : N ↪o N) (x : V) : N := e (valueEquiv 3 x)

def Family (g : ℕ → ℕ) (floor : ℕ) : Prop :=
  ∃ S : Set V, typeLT ((valueEquiv 3) '' S)=rank 3 ∧
    ∀ x∈S,∀ y∈S,x.len<y.len → ∃ s : List Event, ∃ b : Bool,
      Follows (game floor) s (some (x,y,b)) ∧ Spaced g [] s

theorem independent_of_loss (G : SimpleGraph N) (e : N ↪o N)
    (withinLevel : ∀ u v : N,Erdos591Proof.Word.len u=Erdos591Proof.Word.len v → ¬G.Adj (e u) (e v))
    (f : ℕ → ℕ) (floor : ℕ)
    (lose : ((game floor).score (edge G (phys e))).outcome f false)
    (sets : ∀ h : ℕ → ℕ,StrictMono h → Family (f∘h) floor) :
    ∃ I : Set N,G.IsIndepSet I ∧ typeLT I=rank 3 := by
  obtain ⟨h,hh,avoid'⟩ := avoid (game floor) (edge G (phys e)) f lose
  obtain ⟨S,full,plays⟩ := sets h hh
  let L := (valueEquiv 3) '' S
  let I := e '' L
  refine ⟨I,?_,?_⟩
  · have cross {x y : V} (hx : x∈S) (hy : y∈S) (lt : x.len<y.len) : ¬G.Adj (phys e x) (phys e y) := by
      obtain ⟨s,b,fo,sp⟩ := plays x hx y hy lt
      exact avoid' s (some (x,y,b)) fo sp
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩ _
    rcases lt_trichotomy x.len y.len with lt|eq|gt
    · exact cross hx hy lt
    · exact withinLevel _ _ eq
    · exact fun adj => cross hy hx gt adj.symm
  · apply le_antisymm ((Ordinal.type_set_le _).trans_eq (level_type 3))
    let j (x : L) : I := ⟨e x.1,⟨x.1,x.2,rfl⟩⟩
    have mono : StrictMono j := fun _ _ lt => e.strictMono lt
    exact full.ge.trans (RelEmbedding.ofMonotone j mono).ordinal_type_le

theorem normalized (G : SimpleGraph N) (free : G.CliqueFree 3) :
    ∃ e : N ↪o N, (∀ u : N,Erdos591Proof.Word.len (e u)=Erdos591Proof.Word.len u+Erdos591Proof.Word.len u) ∧
    ∀ (f : ℕ → ℕ) (floor : ℕ), ((game floor).score (edge G (phys e))).outcome f false →
      (∀ h : ℕ → ℕ,StrictMono h → Family (f∘h) floor) →
      ∃ I : Set N,G.IsIndepSet I ∧ typeLT I=rank 3 := by
  obtain ⟨e,len,hom⟩ := W19HomogeneousWordLengths.height_three G free
  exact ⟨e,len,independent_of_loss G e hom⟩

end
end W19BuilderSpacedCopy
