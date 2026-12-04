/- SPDX-License-Identifier: Apache-2.0
For countably many ordered blocks embedded in a triangle-free graph,
thin the indices and each block. Beyond a cut depending only on a pair
of blocks, every finite left set has a full common non-neighbor set
in the original right block. The cut works for all such finite sets.
-/
import W19DiagonalSuborders
import W19FilterThinning
import Mathlib.Order.Filter.Finite
namespace W19BlockAvoidance
open Ordinal Filter Set
universe u v

theorem profiles {V : Type v} (g : SimpleGraph V) (hg : g.CliqueFree 3)
    (Row : ℕ → Type u) [∀ i,LinearOrder (Row i)] [∀ i,WellFoundedLT (Row i)]
    [∀ i,Countable (Row i)] [∀ i,Nonempty (Row i)] [∀ i,NoMaxOrder (Row i)]
    (ρ : ℕ → Ordinal.{u}) (types : ∀ i,typeLT (Row i)=ω^(ρ i)) (point : ∀ i, Row i → V) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ U : (i : ℕ) → Ultrafilter (Row (f i)),
      (∀ i T, T∈U i → typeLT T=ω^(ρ (f i))) ∧
      ∃ W : (i : ℕ) → Set (Row (f i)), (∀ i,typeLT (W i)=ω^(ρ (f i))) ∧
      ∀ i j, ∃ z∈W i, ∀ x∈W i, z<x →
        ∀ᶠ y in (U j : Filter (Row (f j))), ¬g.Adj (point (f i) x) (point (f j) y) := by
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
  obtain ⟨f,hf,unlinked⟩ := W19FilterThinning.unlinked g hg (fun i => Ultrafilter.map (point i) (U i))
  let Q (i j : ℕ) (x : Row (f i)) := ∀ᶠ y in (U (f j) : Filter (Row (f j))),
    ¬g.Adj (point (f i) x) (point (f j) y)
  have ev (i j : ℕ) : ∀ᶠ x in (U (f i) : Filter (Row (f i))), Q i j x := by
    simpa only [Q,Ultrafilter.coe_map,Filter.eventually_map] using unlinked i j
  let T (i n : ℕ) : Set (Row (f i)) := {x | ∀ j∈Finset.range (n+1), Q i j x}
  have large (i n : ℕ) : typeLT (T i n)=ω^(ρ (f i)) := by
    apply mass
    exact (Filter.eventually_all_finset _).mpr (fun j _ => ev i j)
  have dec (i : ℕ) : Antitone (T i) := by
    intro n m hn x hx j hj
    exact hx j (Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le (Nat.succ_le_succ hn)))
  have sub (i : ℕ) := W19DiagonalSuborders.diagonal (types (f i)) (T i) (dec i) (large i)
  choose W _ hW cut using sub
  refine ⟨f,hf,(fun i => U (f i)),(fun i => mass (f i)),W,hW,?_⟩
  intro i j
  obtain ⟨z,hz,above⟩ := cut i j
  exact ⟨z,hz,fun x hx hzx => above x hx hzx j (Finset.mem_range.mpr (Nat.lt_succ_self j))⟩

theorem simultaneous {V : Type v} (g : SimpleGraph V) (hg : g.CliqueFree 3)
    (Row : ℕ → Type u) [∀ i,LinearOrder (Row i)] [∀ i,WellFoundedLT (Row i)]
    [∀ i,Countable (Row i)] [∀ i,Nonempty (Row i)] [∀ i,NoMaxOrder (Row i)]
    (ρ : ℕ → Ordinal.{u}) (types : ∀ i,typeLT (Row i)=ω^(ρ i)) (point : ∀ i, Row i → V) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ W : (i : ℕ) → Set (Row (f i)),
      (∀ i,typeLT (W i)=ω^(ρ (f i))) ∧
      ∀ i j, ∃ z∈W i, ∀ L : Finset (Row (f i)), (∀ x∈L, x∈W i ∧ z<x) →
        typeLT {y : Row (f j) | ∀ x∈L, ¬g.Adj (point (f i) x) (point (f j) y)}=ω^(ρ (f j)) := by
  classical
  obtain ⟨f,hf,U,mass,W,hW,cut⟩ := profiles g hg Row ρ types point
  refine ⟨f,hf,W,hW,?_⟩
  intro i j
  obtain ⟨z,hz,above⟩ := cut i j
  refine ⟨z,hz,?_⟩
  intro L hL
  apply mass
  apply (Filter.eventually_all_finset _).mpr
  intro x hx
  exact above x (hL x hx).1 (hL x hx).2
theorem mixed {V : Type v} (g : SimpleGraph V) (hg : g.CliqueFree 3)
    (Row : ℕ → Type u) [∀ i,LinearOrder (Row i)] [∀ i,WellFoundedLT (Row i)]
    [∀ i,Countable (Row i)] [∀ i,Nonempty (Row i)] [∀ i,NoMaxOrder (Row i)]
    (ρ : ℕ → Ordinal.{u}) (types : ∀ i,typeLT (Row i)=ω^(ρ i)) (point : ∀ i, Row i → V) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ W : (i : ℕ) → Set (Row (f i)),
      (∀ i,typeLT (W i)=ω^(ρ (f i))) ∧ ∃ z : (i j : ℕ) → Row (f i),
      (∀ i j, z i j∈W i) ∧ ∀ j (L : Finset (Σ i : ℕ, Row (f i))),
        (∀ x∈L, x.2∈W x.1 ∧ z x.1 j < x.2) →
        typeLT {y : Row (f j) | ∀ x∈L, ¬g.Adj (point (f x.1) x.2) (point (f j) y)}=ω^(ρ (f j)) := by
  classical
  obtain ⟨f,hf,U,mass,W,hW,cut⟩ := profiles g hg Row ρ types point
  choose z hz good using cut
  refine ⟨f,hf,W,hW,z,hz,?_⟩
  intro j L hL
  apply mass
  apply (Filter.eventually_all_finset _).mpr
  intro x hx
  exact good x.1 j x.2 (hL x hx).1 (hL x hx).2

end W19BlockAvoidance
