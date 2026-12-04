/- SPDX-License-Identifier: Apache-2.0
An increasing sequence of centers with prescribed neighborhood ranks,
for every countable order of type omega^(omega^gamma), gamma nonzero.
-/
import W19TransversalGrid
import W19NeighborhoodFusion
import W19OrdinalCoreNarrow
namespace W19GeneralDegreeCenters
open Ordinal Set
theorem centers {V : Type} [LinearOrder V] [WellFoundedLT V] [Countable V] [Nonempty V]
    {γ : Ordinal.{0}} (nonzero : γ≠0) (hV : typeLT V=ω^(ω^γ))
    (G : SimpleGraph V) (noFull : ∀ I : Set V,G.IsIndepSet I → typeLT I≠typeLT V)
    (need : ℕ → Ordinal.{0}) (fits : ∀ i,need i<typeLT V) :
    ∃ c : ℕ → V,StrictMono c ∧ ∀ i,need i≤typeLT (G.neighborSet (c i)) := by
  classical
  let : NoMaxOrder V := isSuccPrelimit_type_lt_iff.mp (hV ▸
    (isSuccLimit_opow_left isSuccLimit_omega0 (opow_ne_zero _ omega0_ne_zero)).isSuccPrelimit)
  have whole : typeLT (univ : Set V)=ω^(ω^γ) :=
    (OrderIso.Set.univ (α := V)).ordinalType_congr.trans hV
  have step (i : ℕ) (z : V) : ∃ v>z,need i≤typeLT (G.neighborSet v) := by
    let T := (univ : Set V) \ Set.Iic z
    have ht : typeLT T=ω^(ω^γ) := W19NeighborhoodPruning.delete_small hV univ whole _
      ((W19NeighborhoodPruning.bounded_prefix_small z).trans_eq hV)
    obtain ⟨j⟩ := type_le_iff'.mp (hV.le.trans_eq ht.symm)
    let into : V ↪o T := OrderEmbedding.ofStrictMono j (fun _ _ h => j.map_rel_iff.mpr h)
    let e : V ↪o V := into.trans (OrderEmbedding.subtype (·∈T))
    have fail (I : Set V) (ind : (G.comap e).IsIndepSet I) : typeLT I≠typeLT V := by
      obtain ⟨h,ord⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e G ind
      exact fun eq => noFull _ h (ord.trans eq)
    obtain ⟨v,h⟩ := W19UniformRanks.cofinal_neighborhoods nonzero hV (G.comap e) fail _ (fits i)
    let emb (x : (G.comap e).neighborSet v) : G.neighborSet (e v) := ⟨e x.val,x.property⟩
    exact ⟨e v,lt_of_not_ge (into v).property.2,h.le.trans
      (W19NeighborhoodPruning.monoBound emb (fun _ _ hab => e.strictMono hab))⟩
  choose point above large using step
  let c : ℕ → V := Nat.rec (point 0 (Classical.choice ‹Nonempty V›)) (fun i old => point (i+1) old)
  refine ⟨c,strictMono_nat_of_lt_succ (fun i => above (i+1) (c i)),?_⟩
  intro i
  cases i with
  | zero => exact large 0 _
  | succ i => exact large (i+1) _
end W19GeneralDegreeCenters
