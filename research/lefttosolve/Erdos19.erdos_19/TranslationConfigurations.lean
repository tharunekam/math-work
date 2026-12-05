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
import UniformConfigurations

/-!
Color EFL configurations using internal matchings and additive symmetries of their shared supports.
-/

namespace Erdos19Packing

open Finset

/-- In a linear support family, a color may be assigned to every support
whose points have internal partners under the same fixed-point-free map.
Two supports of that color meeting at a point would also share its partner. -/
theorem color_of_internal_partners {n : ℕ} (K : Finset (Finset (Fin n)))
    (mate : Fin n → Fin n → Fin n)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (covered : ∀ A ∈ K, ∃ k : Fin n, ∀ x ∈ A, mate k x ∈ A ∧ mate k x ≠ x) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  choose d cert using fun A : K => covered A.val A.property
  refine ⟨d, ?_⟩
  intro A B apart meet same
  obtain ⟨x, hx⟩ := meet
  obtain ⟨ax, bx⟩ := mem_inter.mp hx
  obtain ⟨am, fresh⟩ := cert A x ax
  have bm := (cert B x bx).1
  rw [← same] at bm
  have distinct : A.val ≠ B.val := fun eqn => apart (Subtype.ext eqn)
  exact fresh (card_le_one.mp (linear A.val A.property B.val B.property distinct)
    (mate (d A) x) (mem_inter.mpr ⟨am,bm⟩) x hx)

/-- A family of matchings covering every pair lets all pairs use their
matching color. A larger support only needs one matching that pairs its
own points internally, independently of the number of larger supports. -/
theorem matching_factor_chromaticNumber {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n)
    (mate : Fin n → Fin n → Fin n)
    (pairing : ∀ u v : Fin n, u ≠ v → ∃ k : Fin n, mate k u = v ∧ mate k v = u)
    (heavy : ∀ A ∈ sharedSupports C, 3 ≤ A.card →
      ∃ k : Fin n, ∀ x ∈ A, mate k x ∈ A ∧ mate k x ≠ x) :
    C.graph.chromaticNumber = n := by
  classical
  apply configuration_of_support_family C
  intro _ ranks linear
  apply color_of_internal_partners _ mate linear
  intro A hA
  by_cases h : 3 ≤ A.card
  · exact heavy A hA h
  have minSize := ranks A hA
  obtain ⟨u, v, uv, rfl⟩ := card_eq_two.mp (show A.card = 2 by omega)
  obtain ⟨k, ku, kv⟩ := pairing u v uv
  refine ⟨k, ?_⟩
  intro x hx
  rcases mem_insert.mp hx with xu | xv
  · subst x
    rw [ku]
    exact ⟨by simp,uv.symm⟩
  · have eqn := mem_singleton.mp xv
    subst x
    rw [kv]
    exact ⟨by simp,uv⟩

/-- More generally, a fixed-point-free reflection on each large support
suffices over any abelian group labeling the indices. A pair is always
swapped by reflection in the sum of its labels. The label group can have
odd or even order. -/
theorem reflection_chromaticNumber {V G : Type*} [AddCommGroup G] {n : ℕ}
    (C : Erdos19.EFLConfig V n) (label : Fin n ≃ G)
    (heavy : ∀ A ∈ sharedSupports C, 3 ≤ A.card →
      ∃ k : G, ∀ x ∈ A, label.symm (k - label x) ∈ A ∧ k ≠ label x + label x) :
    C.graph.chromaticNumber = n := by
  let mate (k x : Fin n) := label.symm (label k - label x)
  apply matching_factor_chromaticNumber C mate
  · intro u v _
    refine ⟨label.symm (label u + label v), ?_, ?_⟩
    · change label.symm (label (label.symm (label u + label v)) - label u) = v
      simp
    · change label.symm (label (label.symm (label u + label v)) - label v) = u
      simp
  · intro A hA size
    obtain ⟨k, cert⟩ := heavy A hA size
    refine ⟨label.symm k, ?_⟩
    intro x hx
    change label.symm (label (label.symm k) - label x) ∈ A ∧
      label.symm (label (label.symm k) - label x) ≠ x
    rw [label.apply_symm_apply]
    refine ⟨(cert x hx).1, ?_⟩
    intro fixed
    have eqn : k - label x = label x := by
      simpa only [label.apply_symm_apply] using congrArg label fixed
    exact (cert x hx).2 (sub_eq_iff_eq_add.mp eqn)

/-- On a binary additive group, all two-point supports have an internal
translation. If every larger support also admits a nonzero translation,
the original EFL graph has chromatic number n. This includes affine
subspace cosets in any mixture of dimensions. -/
theorem binary_translation_chromaticNumber {V G : Type*} [AddCommGroup G] {n : ℕ}
    (C : Erdos19.EFLConfig V n) (label : Fin n ≃ G)
    (binary : ∀ x : G, x + x = 0)
    (heavy : ∀ A ∈ sharedSupports C, 3 ≤ A.card →
      ∃ d : G, d ≠ 0 ∧ ∀ x ∈ A, label.symm (label x + d) ∈ A) :
    C.graph.chromaticNumber = n := by
  let mate (k x : Fin n) := label.symm (label x + label k)
  apply matching_factor_chromaticNumber C mate
  · intro u v uv
    refine ⟨label.symm (label u + label v), ?_, ?_⟩
    · change label.symm (label u + label (label.symm (label u + label v))) = v
      rw [label.apply_symm_apply, ← add_assoc, binary, zero_add, label.symm_apply_apply]
    · change label.symm (label v + label (label.symm (label u + label v))) = u
      rw [label.apply_symm_apply, add_comm (label u) (label v), ← add_assoc, binary,
        zero_add, label.symm_apply_apply]
  · intro A hA size
    obtain ⟨d, nonzero, stable⟩ := heavy A hA size
    refine ⟨label.symm d, ?_⟩
    intro x hx
    change label.symm (label x + label (label.symm d)) ∈ A ∧
      label.symm (label x + label (label.symm d)) ≠ x
    rw [label.apply_symm_apply]
    refine ⟨stable x hx, ?_⟩
    intro fixed
    have eqn : label x + d = label x := by
      simpa only [label.apply_symm_apply] using congrArg label fixed
    exact nonzero (add_left_cancel (show label x + d = label x + 0 by simpa using eqn))

end Erdos19Packing
