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
import ReservedPaletteExtension

/-!
A matching-cover criterion for coloring Erdős–Faber–Lovász configurations.
-/

open Finset

namespace Erdos19Packing

/-- A selected heavy support leaves a matching among the pairs it misses.
At most n pairs meet every selected heavy support. -/
def MatchingCoverCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  let K := sharedSupports C
  let P := K.filter (fun A => A.card = 2)
  let H := K.filter (fun A => 3 ≤ A.card)
  8 ≤ n ∧ H.card ≤ n ∧ ∃ D ⊆ H,
    (∀ A ∈ D, ∀ e ∈ P, Disjoint e A → ∀ f ∈ P, Disjoint f A → e ≠ f → Disjoint e f) ∧
    (P.filter fun e => ∀ A ∈ D, (e ∩ A).Nonempty).card ≤ n

/-- Reserve the colors of all selected heavy supports at once. The
hypothesis depends only on the incidences of the support family. -/
theorem matching_cover_chromaticNumber {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n)
    (covered : MatchingCoverCovered C) : C.graph.chromaticNumber = n := by
  classical
  let K := sharedSupports C
  let P := K.filter fun A => A.card = 2
  let H := K.filter fun A => 3 ≤ A.card
  obtain ⟨hn, cap, D, inside, matching, few⟩ := covered
  apply configuration_of_support_family C
  intro _ ranks linear
  have whole : P ∪ H = K := pair_heavy_union K ranks
  have lin : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1 := by
    rw [whole]
    exact linear
  obtain ⟨c,inj⟩ := exists_heavy_injection H cap ⟨0,by omega⟩
  have forbidden (A) (hA : A ∈ D) (e) : c A ∉ W64.PairPalette.supportList H c e ↔ (e ∩ A).Nonempty := by
    rw [W64.PairPalette.not_mem_supportList_iff]
    constructor
    · rintro ⟨F,hF,hit,eqn⟩
      exact inj hF (inside hA) eqn ▸ hit
    · exact fun hit => ⟨A,inside hA,hit,rfl⟩
  have avoids (A) (hA : A ∈ D) (e) (eligible : c A ∈ W64.PairPalette.supportList H c e) : Disjoint e A := by
    by_contra bad
    exact (forbidden A hA e).2 (not_disjoint_iff_nonempty_inter.mp bad) eligible
  have sub : (P.filter fun e => Disjoint (D.image c) (W64.PairPalette.supportList H c e)) ⊆
      P.filter (fun e => ∀ A ∈ D, (e ∩ A).Nonempty) := by
    intro e he
    obtain ⟨ep,sep⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨ep,fun A hA => ?_⟩
    apply (forbidden A hA e).1
    exact fun h => disjoint_left.mp sep (mem_image.mpr ⟨A,hA,rfl⟩) h
  obtain ⟨d,_,good⟩ := W64.PairPalette.color_with_reserved_matchings P H hn
    (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2) lin c inj (D.image c)
    (by
      intro k hk e he ke f hf kf ne
      obtain ⟨A,hA,rfl⟩ := mem_image.mp hk
      exact matching A hA e he (avoids A hA e ke) f hf (avoids A hA f kf) ne)
    ((card_le_card sub).trans few)
  rw [whole] at good
  exact ⟨fun A => d A.val, fun A B ne => good A.val A.property B.val B.property
    (fun h => ne (Subtype.ext h))⟩

end Erdos19Packing
