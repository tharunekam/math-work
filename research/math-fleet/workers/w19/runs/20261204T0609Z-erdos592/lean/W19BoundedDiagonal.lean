/- SPDX-License-Identifier: Apache-2.0
Exact physical block formulation of the first transfinite one-summand arrow.
Every block is bounded in a distinct row and has a prescribed smaller rank.
-/
import W19CofinalRowBlocks
namespace W19BoundedDiagonal
open Ordinal Set W19OmegaRows W19CofinalRowBlocks
noncomputable section

structure Blocks where
  level : ℕ → ℕ
  increasing : StrictMono level
  point : (n : ℕ) → (rank n).ToType ↪o Carrier
  bound : ℕ → Carrier
  point_level : ∀ n x, height (point n x) = level n
  bound_level : ∀ n, height (bound n) = level n
  bounded : ∀ n x, point n x < bound n

def support (B : Blocks) : Set Carrier := ⋃ n, Set.range (B.point n)

private def floor (next : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => next n (floor next n)+1

theorem inside (S : Set Carrier) (hs : typeLT S = target) : ∃ B : Blocks, support B ⊆ S := by
  classical
  choose next high z hz using (bounded_iff S).mp hs
  let f (n : ℕ) := next n (floor next n)
  have hf : StrictMono f := strictMono_nat_of_lt_succ (fun n => by
    exact (Nat.lt_succ_self _).trans_le (high (n+1) (floor next (n+1))))
  let bound (n : ℕ) := z n (floor next n)
  have matchType (n : ℕ) : typeLT (rank n).ToType = typeLT (Set.Iio (bound n)) :=
    (Ordinal.type_toType _).trans (hz n _).symm
  let rel (n : ℕ) := Classical.choice (Ordinal.type_eq.mp (matchType n))
  let pick (n : ℕ) := OrderIso.ofRelIsoLT (rel n)
  let point (n : ℕ) (x : (rank n).ToType) : Carrier := (pick n x).val.val.val
  have hm (n : ℕ) : StrictMono (point n) := fun _ _ h => (pick n).strictMono h
  let B : Blocks :=
    { level := f, increasing := hf, point := fun n => OrderEmbedding.ofStrictMono _ (hm n)
      bound := fun n => (bound n).val.val
      bound_level := fun n => (bound n).property
      point_level := fun n x => (pick n x).val.property
      bounded := fun n x => (pick n x).property }
  refine ⟨B,?_⟩
  intro x hx
  obtain ⟨n,y,rfl⟩ := Set.mem_iUnion.mp hx
  exact (pick n y).val.val.property

theorem full (B : Blocks) : typeLT (support B) = target := by
  apply (full_iff _).mpr
  intro n
  let f (x : (rank n).ToType) : Slice (support B) (B.level n) :=
    ⟨⟨B.point n x,Set.mem_iUnion.mpr ⟨n,x,rfl⟩⟩,B.point_level n x⟩
  exact ⟨_, (Ordinal.type_toType _).ge.trans
    (W19NeighborhoodPruning.monoBound f (fun _ _ h => (B.point n).strictMono h))⟩

theorem ramsey_iff : OrdinalCardinalRamsey target target 3 ↔
    ∀ g : SimpleGraph Carrier, g.CliqueFree 3 →
      (∀ x y, height x = height y → ¬ g.Adj x y) →
      ∃ B : Blocks, g.IsIndepSet (support B) := by
  rw [ramsey_iff_distinct_rows]
  constructor
  · intro h g hg rows
    obtain ⟨S,ind,hs⟩ := h g hg rows
    obtain ⟨B,sub⟩ := inside S hs
    refine ⟨B,?_⟩
    intro x hx y hy hne
    exact ind (sub hx) (sub hy) hne
  · intro h g hg rows
    obtain ⟨B,ind⟩ := h g hg rows
    exact ⟨_,ind,full B⟩
end
end W19BoundedDiagonal
