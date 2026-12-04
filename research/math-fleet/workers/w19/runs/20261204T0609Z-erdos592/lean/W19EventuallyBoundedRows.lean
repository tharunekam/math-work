/- SPDX-License-Identifier: Apache-2.0
Simultaneously select full ordered rows. Outside a bounded left prefix,
each vertex has a bounded right neighborhood in the selected target row.
The ordinal bounds are allowed to depend on both rows and the vertex.
-/
import W19UltrafilterDecisions
namespace W19EventuallyBoundedRows
open Ordinal Filter Set
universe u v
theorem select {V : Type v} (g : SimpleGraph V) (hg : g.CliqueFree 3)
    (Row : ℕ → Type u) [∀ i,LinearOrder (Row i)] [∀ i,WellFoundedLT (Row i)]
    [∀ i,Countable (Row i)] [∀ i,Nonempty (Row i)] [∀ i,NoMaxOrder (Row i)]
    (ρ : ℕ → Ordinal.{u}) (types : ∀ i,typeLT (Row i)=ω^(ρ i)) (point : ∀ i, Row i → V) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ W : (i : ℕ) → Set (Row (f i)),
      (∀ i,typeLT (W i)=ω^(ρ (f i))) ∧
      ∀ i j, ∃ z∈W i, ∀ x∈W i, z<x → ∃ w∈W j, ∀ y∈W j, w<y →
        ¬g.Adj (point (f i) x) (point (f j) y) := by
  classical
  have pick (i : ℕ) : ∃ U : Ultrafilter (Row i), ∀ T∈U, typeLT T=ω^(ρ i) := by
    obtain ⟨U,_,hu⟩ := W19OrdinalUltrafilter.exists_full Set.univ (ρ i)
      ((OrderIso.Set.univ (α := Row i)).ordinalType_congr.trans (types i))
    refine ⟨U,?_⟩
    intro T ht
    have eq := hu T ht
    rw [Set.univ_inter T] at eq
    exact eq
  choose U mass using pick
  obtain ⟨f,hf,h⟩ := W19FilterThinning.unlinked g hg (fun i => Ultrafilter.map (point i) (U i))
  let farther (i j : ℕ) (x : Row (f i)) : Set (Row (f j)) :=
    {y | ¬g.Adj (point (f i) x) (point (f j) y)}
  let Good (i j : ℕ) : Set (Row (f i)) := {x | farther i j x ∈ U (f j)}
  have allgood (i j : ℕ) : Good i j∈U (f i) := by
    change ∀ᶠ x in (U (f i) : Filter (Row (f i))), ∀ᶠ y in (U (f j) : Filter (Row (f j))), ¬g.Adj (point (f i) x) (point (f j) y)
    simpa only [Ultrafilter.coe_map,Filter.eventually_map] using h i j
  let J := ℕ ⊕ (Σ i : ℕ, Row (f i))
  let test (i : ℕ) : J → Set (Row (f i))
    | .inl j => Good i j
    | .inr ⟨j,x⟩ => farther j i x
  have refineRow (i : ℕ) := W19UltrafilterDecisions.stabilize _ (types (f i)) (U (f i))
    (mass _) (test i)
  choose W hW cut using refineRow
  refine ⟨f,hf,W,hW,?_⟩
  intro i j
  obtain ⟨z,hz,left⟩ := cut i (Sum.inl j)
  refine ⟨z,hz,?_⟩
  intro x hx hzx
  have hset : farther i j x∈U (f j) := (left x hx hzx).mpr (allgood i j)
  obtain ⟨w,hw,right⟩ := cut j (Sum.inr ⟨i,x⟩)
  exact ⟨w,hw,fun y hy hwy => (right y hy hwy).mpr hset⟩
end W19EventuallyBoundedRows
