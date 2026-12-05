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
import FormalConjectures.ErdosProblems.«19»
import UniformRange

/-!
Uniform shared-vertex multiplicity in an Erdős–Faber–Lovász configuration.
-/

open Finset

namespace Erdos19Packing

/-- The clique labels containing v, viewed as a line on the n labels. -/
noncomputable def cliqueSupport {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n)
    (v : V) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => v ∈ C.A i

/-- The dual supports belonging to shared vertices. -/
noncomputable def sharedSupports {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) :
    Finset (Finset (Fin n)) := C.sharedSet.image (cliqueSupport C)

/-- A proper coloring of this configuration's actual support family suffices
for its graph. The family is linear and every member has size at least two. -/
theorem configuration_of_support_family {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n)
    (family : let K := sharedSupports C
              (∀ A ∈ K, 2 ≤ A.card) →
              (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) →
              ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B) :
    C.graph.chromaticNumber = n := by
  classical
  let s := cliqueSupport C
  let K := C.sharedSet.image s
  have incidence {v : V} {i : Fin n} : i ∈ s v ↔ v ∈ C.A i := by simp [s, cliqueSupport]
  have lin {u v : V} (ne : u ≠ v) : (s u ∩ s v).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ij
    have vi := mem_inter.mp hi
    have vj := mem_inter.mp hj
    apply ne
    exact card_le_one.mp (C.inter_le i j ij) u
      (mem_inter.mpr ⟨incidence.mp vi.1, incidence.mp vj.1⟩) v
      (mem_inter.mpr ⟨incidence.mp vi.2, incidence.mp vj.2⟩)
  have rankK : ∀ A ∈ K, 2 ≤ A.card := by
    intro A hA
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hA
    obtain ⟨i, j, ne, hi, hj⟩ := (mem_filter.mp hu).2
    have both : ({i,j} : Finset (Fin n)) ⊆ s u := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨incidence.mpr hi, incidence.mpr hj⟩
    simpa only [card_pair ne] using card_le_card both
  have linK : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1 := by
    intro A hA B hB ne
    obtain ⟨u, _, rfl⟩ := mem_image.mp hA
    obtain ⟨v, _, rfl⟩ := mem_image.mp hB
    exact lin (fun eqn => ne (congrArg s eqn))
  obtain ⟨color, good⟩ := family rankK linK
  let col (v : V) : Fin n := if h : v ∈ C.sharedSet then color ⟨s v, mem_image_of_mem s h⟩
    else ⟨0, by
      obtain ⟨i, hi⟩ := C.cover v
      rw [← C.card_eq i]
      exact card_pos.mpr ⟨v,hi⟩⟩
  refine le_antisymm (SimpleGraph.Colorable.chromaticNumber_le (C.colorable_of_sharedColoring col ?_))
    C.le_chromaticNumber
  intro i u v hu hv su sv same
  have inside (w : V) (hw : w ∈ C.A i) (sw : C.IsShared w) : w ∈ C.sharedSet :=
    mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ i, hw⟩,sw⟩
  have mu := inside u hu su
  have mv := inside v hv sv
  by_contra ne
  have distinct : s u ≠ s v := by
    intro eqn
    have tiny := lin ne
    rw [eqn, inter_self] at tiny
    have rank : 2 ≤ (s v).card := rankK _ (mem_image_of_mem s mv)
    omega
  have hit : (s u ∩ s v).Nonempty := ⟨i, mem_inter.mpr ⟨incidence.mpr hu, incidence.mpr hv⟩⟩
  apply good ⟨s u, mem_image_of_mem s mu⟩ ⟨s v, mem_image_of_mem s mv⟩
    (fun eqn => distinct (congrArg Subtype.val eqn)) hit
  simpa only [col, dif_pos mu, dif_pos mv] using same

/-- Transfer a coloring theorem for bounded-rank supports to the graph of an EFL
configuration. Only shared vertices are used to build the support family. -/
theorem bounded_configuration_of_families {V : Type*} {n r R : ℕ}
    (C : Erdos19.EFLConfig V n) (_hr : 2 ≤ r)
    (bounds : ∀ v ∈ C.sharedSet, r ≤ (cliqueSupport C v).card ∧ (cliqueSupport C v).card ≤ R)
    (families : ∀ K : Finset (Finset (Fin n)), (∀ A ∈ K, r ≤ A.card ∧ A.card ≤ R) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) → K.card ≤ C.sharedSet.card →
      ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B) :
    C.graph.chromaticNumber = n := by
  classical
  apply configuration_of_support_family C
  intro _ _ linear
  apply families (sharedSupports C) _ linear card_image_le
  intro A ha
  obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
  exact bounds v hv

/-- Transfer for the special case in which all shared vertices have the
same multiplicity. -/
theorem uniform_configuration_of_families {V : Type*} {n r : ℕ}
    (C : Erdos19.EFLConfig V n) (hr : 2 ≤ r)
    (uniform : ∀ v ∈ C.sharedSet, (cliqueSupport C v).card = r)
    (families : ∀ K : Finset (Finset (Fin n)), (∀ A ∈ K, A.card = r) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) → K.card ≤ C.sharedSet.card →
      ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B) :
    C.graph.chromaticNumber = n := by
  apply bounded_configuration_of_families (R := r) C hr
    (fun v hv => ⟨(uniform v hv).ge, (uniform v hv).le⟩)
  intro K bounds linear small
  exact families K (fun A ha => le_antisymm (bounds A ha).2 (bounds A ha).1) linear small

/-- Erdős 19 for configurations with uniform shared-vertex multiplicity and
the displayed bound on the number of shared vertices. -/
theorem uniform_configuration_chromaticNumber {V : Type*} {n r : ℕ}
    (C : Erdos19.EFLConfig V n) (hr : 3 ≤ r) (high : 2 * r * r - r ≤ n)
    (uniform : ∀ v ∈ C.sharedSet, (cliqueSupport C v).card = r)
    (cutoff : C.sharedSet.card + (2 * ((n - 1) / (r - 1) + (r - 1) * (r - 1)) + r * r)
        ≤ 3 * n) : C.graph.chromaticNumber = n := by
  apply uniform_configuration_of_families C (by omega : 2 ≤ r) uniform
  intro K rankK linK sizeK
  exact uniform_range K hr high rankK linK (by omega)

end Erdos19Packing
