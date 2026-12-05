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
import FusionReduction
import UniformConfigurations

/-!
Reduction to support families with high minimum conflict degree and diameter at most two.
-/

open Finset

namespace Erdos19Packing

/-- In a deletion-minimal obstruction every support meets at least n other supports. -/
def HasFullConflictDegree {n : ℕ} (K : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ K, n ≤ ((K.erase A).filter fun D => (A ∩ D).Nonempty).card

private theorem insert_low_conflict_support {n : ℕ} (K : Finset (Finset (Fin n)))
    {A : Finset (Fin n)} (low : ((K.erase A).filter fun D => (A ∩ D).Nonempty).card < n)
    (smaller : HasSupportColoring (K.erase A)) : HasSupportColoring K := by
  classical
  obtain ⟨d,proper⟩ := smaller
  let N := (K.erase A).filter fun D => (A ∩ D).Nonempty
  have room : (N.image d).card < (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le low
  obtain ⟨k,_,free⟩ := exists_mem_notMem_of_card_lt_card room
  let c (F : Finset (Fin n)) := if F = A then k else d F
  have other (F) (hf : F ∈ K) (diff : F ≠ A) (hit : (A ∩ F).Nonempty) : d F ≠ k :=
    fun eqn => free (mem_image.mpr ⟨F,mem_filter.mpr ⟨mem_erase.mpr ⟨diff,hf⟩,hit⟩,eqn⟩)
  refine ⟨c,?_⟩
  intro F hf G hg ne hit
  by_cases fa : F = A
  · subst F
    simpa only [c,if_pos rfl,if_neg ne.symm] using (other G hg ne.symm hit).symm
  · by_cases ga : G = A
    · subst G
      simpa only [c,if_pos rfl,if_neg fa] using other F hf fa (by simpa only [inter_comm] using hit)
    · simpa only [c,if_neg fa,if_neg ga] using
        proper F (mem_erase.mpr ⟨fa,hf⟩) G (mem_erase.mpr ⟨ga,hg⟩) ne hit

/-- It suffices to treat linear support families that simultaneously have
minimum conflict degree at least n and support-intersection diameter at most two.
Deletion and fusion each strictly reduce the number of supports at fixed n. -/
theorem coloring_of_fusion_core {n : ℕ}
    (solve : ∀ K : Finset (Finset (Fin n)), (∀ F ∈ K, 2 ≤ F.card) →
      (∀ F ∈ K, ∀ G ∈ K, F ≠ G → (F ∩ G).card ≤ 1) →
      SupportDiameterTwo K → HasFullConflictDegree K → HasSupportColoring K)
    (K : Finset (Finset (Fin n))) (ranks : ∀ F ∈ K, 2 ≤ F.card)
    (linear : ∀ F ∈ K, ∀ G ∈ K, F ≠ G → (F ∩ G).card ≤ 1) : HasSupportColoring K := by
  classical
  suffices all : ∀ m (S : Finset (Finset (Fin n))), S.card = m →
      (∀ F ∈ S, 2 ≤ F.card) →
      (∀ F ∈ S, ∀ G ∈ S, F ≠ G → (F ∩ G).card ≤ 1) → HasSupportColoring S by
    exact all K.card K rfl ranks linear
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S size rank lin
    by_cases light : ∃ A ∈ S, ((S.erase A).filter fun F => (A ∩ F).Nonempty).card < n
    · obtain ⟨A,ha,low⟩ := light
      have sub := erase_subset A S
      apply insert_low_conflict_support S low
      exact ih (S.erase A).card (size ▸ card_erase_lt_of_mem ha) (S.erase A) rfl
        (fun F hf => rank F (sub hf)) (fun F hf G hg => lin F (sub hf) G (sub hg))
    have degree : HasFullConflictDegree S := fun A ha => le_of_not_gt (fun h => light ⟨A,ha,h⟩)
    by_cases canFuse : ∃ A ∈ S, ∃ D ∈ S, A ≠ D ∧ Disjoint A D ∧
        ∀ F ∈ S, ¬ ((F ∩ A).Nonempty ∧ (F ∩ D).Nonempty)
    · obtain ⟨A,ha,D,hd,ne,apart,none⟩ := canFuse
      obtain ⟨T,lt,rt,lt',lift⟩ := fuse_distant_supports S rank lin ha hd ne apart none
      exact lift (ih T.card (by omega) T rfl rt lt')
    · apply solve S rank lin ?_ degree
      intro A ha D hd ne apart
      by_contra none
      exact canFuse ⟨A,ha,D,hd,ne,apart,fun F hf hit => none ⟨F,hf,hit⟩⟩

/-- The canonical root follows from coloring only these irreducible families at
orders at least four. The small-order theorem used here has a proof in the pinned
source. -/
theorem erdos19_of_fusion_core
    (solve : ∀ n : ℕ, 4 ≤ n → ∀ K : Finset (Finset (Fin n)), (∀ F ∈ K, 2 ≤ F.card) →
      (∀ F ∈ K, ∀ G ∈ K, F ≠ G → (F ∩ G).card ≤ 1) →
      SupportDiameterTwo K → HasFullConflictDegree K → HasSupportColoring K) :
    type_of% @Erdos19.erdos_19 := by
  intro V n C
  by_cases small : n ≤ 3
  · exact Erdos19.erdos_19.variants.le_three C small
  apply configuration_of_support_family C
  intro K ranks linear
  obtain ⟨d,good⟩ := coloring_of_fusion_core (solve n (by omega)) K ranks linear
  exact ⟨fun A => d A.val, fun A B diff => good A.val A.property B.val B.property
    (fun eqn => diff (Subtype.ext eqn))⟩

end Erdos19Packing
