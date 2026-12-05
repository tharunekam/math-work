/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import TwoTransversalConfigurations
import OneBlockerSharedColor
import OneBlockerHall
import MatchingConfigurations
import FewPairsConfigurations

/-!
Extending a precoloring over at most as many pairs as clique indices.
-/

namespace W64.PairPalette

open Finset

/-- An arbitrary injective precoloring of the heavy supports extends across
up to n pair supports in a linear family on n ≥ 8 points. -/
theorem color_at_most_n_pairs {n : ℕ} (P H : Finset (Finset (Fin n)))
    (hn : 8 ≤ n) (pcap : P.card ≤ n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n)))) :
    ∃ d : Finset (Fin n) → Fin n, (∀ A ∈ H, d A = c A) ∧
      ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).Nonempty → d e ≠ d f := by
  classical
  by_cases short : P.card ≠ n
  · exact color_near_full_pairs P H hn (by omega) pair large linear c inj
  have count : P.card = n := not_not.mp short
  have one (A) (hA : A ∈ H) (e) (he : e ∈ P) (hit : (e ∩ A).Nonempty) : (e ∩ A).card = 1 := by
    have diff : e ≠ A := by
      intro eqn
      have small := pair e he
      rw [eqn] at small
      have big := large A hA
      omega
    have up := linear e (mem_union_left _ he) A (mem_union_right _ hA) diff
    have lo := card_pos.mpr hit
    omega
  by_cases hasB : ∃ B ∈ H, ∀ e ∈ P, (e ∩ B).Nonempty
  · obtain ⟨B,hB,hitB⟩ := hasB
    by_cases another : ∃ D ∈ H, B ≠ D ∧ ∀ e ∈ P, (e ∩ D).Nonempty
    · obtain ⟨D,hD,bd,hitD⟩ := another
      exact color_two_transversals P H c pair large linear inj hB hD bd
        (fun e he => one B hB e he (hitB e he)) (fun e he => one D hD e he (hitD e he))
    · have unique (D) (hD : D ∈ H) (db : D ≠ B) : ∃ e ∈ P, Disjoint e D := by
        by_contra! denied
        exact another ⟨D,hD,db.symm,fun e he => not_disjoint_iff_nonempty_inter.mp (denied e he)⟩
      obtain ⟨a,ha,b,hb,ne,apart,k,hk⟩ := one_blocker_shared_color P H c B hB pair large linear inj
        (fun e he => one B hB e he (hitB e he)) count.ge
      exact color_one_blocker_of_repeat P H hn count pair large linear c inj hB hitB unique ha hb ne apart
        (mem_inter.mp hk).1 (mem_inter.mp hk).2
  · apply color_full_union_pairs P H hn count pair large linear c inj
    apply Subset.antisymm (subset_univ _)
    intro k _
    by_contra absent
    have notListed (e) (he : e ∈ P) : k ∉ supportList H c e :=
      fun listed => absent (mem_biUnion.mpr ⟨e,he,listed⟩)
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨B,hB,_,col⟩ := not_mem_supportList_iff.mp (notListed e he)
    apply hasB
    refine ⟨B,hB,?_⟩
    intro f hf
    obtain ⟨D,hD,hit,same⟩ := not_mem_supportList_iff.mp (notListed f hf)
    have eqn : D = B := inj hD hB (same.trans col.symm)
    simpa only [eqn] using hit

end W64.PairPalette

namespace Erdos19Packing

open Finset

/-- Both the pair family and the family of larger shared supports fit separately
in n colors. Their union may have more than n members. -/
def PairCountCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  let K := sharedSupports C
  8 ≤ n ∧ (K.filter fun A => A.card = 2).card ≤ n ∧ (K.filter fun A => 3 ≤ A.card).card ≤ n

/-- The graph of an EFL configuration is n-chromatic when n ≥ 8 and each
of the two support families has cardinality at most n. -/
theorem pair_count_chromaticNumber {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n)
    (covered : PairCountCovered C) : C.graph.chromaticNumber = n := by
  classical
  let K := sharedSupports C
  let P := K.filter fun A => A.card = 2
  let H := K.filter fun A => 3 ≤ A.card
  obtain ⟨hn, pcap, hcap⟩ := covered
  change P.card ≤ n at pcap
  change H.card ≤ n at hcap
  apply configuration_of_support_family C
  intro _ ranks linear
  have whole : P ∪ H = K := pair_heavy_union K ranks
  have lin : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1 := by
    rw [whole]
    exact linear
  obtain ⟨c,inj⟩ := exists_heavy_injection H hcap ⟨0,by omega⟩
  obtain ⟨d,_,good⟩ := W64.PairPalette.color_at_most_n_pairs P H hn pcap
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2) lin c inj
  rw [whole] at good
  exact ⟨fun A => d A.val, fun A B ne => good A.val A.property B.val B.property
    (fun h => ne (Subtype.ext h))⟩

end Erdos19Packing
