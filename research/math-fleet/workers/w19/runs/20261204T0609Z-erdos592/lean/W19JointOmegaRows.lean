/- SPDX-License-Identifier: Apache-2.0
Normalize both physical labels and adjacency on one full suborder of the
first transfinite one-summand carrier, for any infinite reservoir.
-/
import W19OmegaRowNormal
import W19OmegaSparse
namespace W19JointOmegaRows
open Ordinal Set W19OmegaRows W19OmegaSparse
noncomputable section

structure Family where
  heights : ℕ → ℕ
  strict : StrictMono heights
  embedding : Carrier ↪o Carrier
  rows : (i : ℕ) → Set (Nest ℕ (heights i))
  mass : ∀ i,typeLT (rows i)=rank (heights i)

def atPoint (F : Family) (i : ℕ) (x : Nest ℕ (F.heights i)) : Carrier :=
  F.embedding (row _ x)

theorem full (F : Family) : typeLT (W19OmegaRowNormal.image F.embedding F.heights F.rows)=target :=
  W19OmegaRowNormal.full_image _ _ F.strict _ F.mass

def Regular (g : SimpleGraph Carrier) (F : Family) : Prop :=
  (∀ i x y, ¬g.Adj (atPoint F i x) (atPoint F i y)) ∧
  ∀ i j, ∃ z∈F.rows i, ∀ x∈F.rows i, z<x → ∃ w∈F.rows j, ∀ y∈F.rows j, w<y →
    ¬g.Adj (atPoint F i x) (atPoint F j y)

def Physical (H : Set ℕ) (F : Family) : Prop :=
  (∃ first : ℕ → ℕ, StrictMono first ∧
    ∀ i x, wellFormed (atPoint F i x) ∧ ∃ t, sequence (atPoint F i x)=first i::t ∧
      (sequence (atPoint F i x)).Pairwise (· < ·) ∧ ∀ y∈sequence (atPoint F i x), y∈H) ∧
  (∀ i j, i≠j → ∀ x y, ∀ n∈sequence (atPoint F i x), n∉sequence (atPoint F j y))

theorem normalize (g : SimpleGraph Carrier) (hg : g.CliqueFree 3) (H : Set ℕ) (hH : H.Infinite) :
    ∃ F : Family, Regular g F ∧ Physical H F := by
  classical
  have (n : ℕ) : NoMaxOrder (Nest ℕ n) := W19OmegaRowNormal.no_last n
  obtain ⟨e,first,hfirst,physical,disjoint⟩ := physical_copy H hH
  let G := g.comap e
  have hG : G.CliqueFree 3 := hg.comap (SimpleGraph.Embedding.comap e.toEmbedding g).isContained
  obtain ⟨d,raise,ind⟩ := homogeneous_rows G hG
  obtain ⟨f,hf,W,hW,links⟩ := W19EventuallyBoundedRows.select g hg (Nest ℕ)
    (fun n => (ω : Ordinal.{0})^(n : Ordinal.{0})) level_type (fun n x => e (d (row n x)))
  let F : Family := ⟨f,hf,d.trans e,W,hW⟩
  refine ⟨F,⟨fun i x y => ind (row _ x) (row _ y) rfl,links⟩,?_⟩
  constructor
  · refine ⟨fun i => first (f i+1),fun i j h => hfirst (Nat.succ_lt_succ (hf h)),?_⟩
    intro i x
    obtain ⟨_,hw,t,ht,hord,mem⟩ := physical (d (row (f i) x))
    refine ⟨hw,t,?_,hord,mem⟩
    change sequence (e (d (row _ x)))=first (f i+1)::t
    rw [ht,raise]; rfl
  · intro i j hij x y
    apply disjoint
    change height (d (row (f i) x)) ≠ height (d (row (f j) y))
    rw [raise,raise]
    exact fun h => hij (hf.injective (Nat.succ.inj h))
end
end W19JointOmegaRows
