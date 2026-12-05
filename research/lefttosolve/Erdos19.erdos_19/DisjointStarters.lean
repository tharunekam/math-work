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
Translate a family of pairwise disjoint base blocks by elements of a finite
group to color any subfamily of the resulting supports. In cyclic design
terminology the translates of a partial parallel class remain disjoint.
-/

namespace Erdos19Packing

/-- A support uses its translating element as a color. Two supports with the
same color and a common point must come from the same disjoint starter and
are therefore equal. Each support may choose any one representation. -/
theorem color_of_disjoint_starters {G : Type*} [AddGroup G] {n : ℕ}
    (K : Finset (Finset (Fin n))) (label : Fin n ≃ G) (starters : Finset (Finset G))
    (apart : ∀ B ∈ starters, ∀ D ∈ starters, B ≠ D → Disjoint B D)
    (fit : ∀ A ∈ K, ∃ g : G, ∃ B ∈ starters, ∀ x : Fin n, x ∈ A ↔ -g + label x ∈ B) :
    ∃ c : K → Fin n, ∀ A D : K, A ≠ D → (A.val ∩ D.val).Nonempty → c A ≠ c D := by
  classical
  choose shift base inside describes using fun A : K => fit A.val A.property
  refine ⟨fun A => label.symm (shift A), ?_⟩
  intro A D distinct meet same
  have eqShift : shift A = shift D := label.symm.injective same
  have eqBase : base A = base D := by
    by_contra different
    obtain ⟨x, hx⟩ := meet
    obtain ⟨ax, dx⟩ := Finset.mem_inter.mp hx
    have first := (describes A x).mp ax
    have second := (describes D x).mp dx
    rw [← eqShift] at second
    exact Finset.disjoint_left.mp (apart _ (inside A) _ (inside D) different) first second
  apply distinct
  apply Subtype.ext
  ext x
  rw [describes A x, describes D x, eqShift, eqBase]

/-- The EFL graph has chromatic number n when every shared support is a left
translate of one of a family of pairwise disjoint starters. Ranks can vary,
and the configuration may contain any subset of the translates. -/
theorem disjoint_starter_chromaticNumber {V G : Type*} [AddGroup G] {n : ℕ}
    (C : Erdos19.EFLConfig V n) (label : Fin n ≃ G) (starters : Finset (Finset G))
    (apart : ∀ B ∈ starters, ∀ D ∈ starters, B ≠ D → Disjoint B D)
    (fit : ∀ A ∈ sharedSupports C, ∃ g : G, ∃ B ∈ starters,
      ∀ x : Fin n, x ∈ A ↔ -g + label x ∈ B) : C.graph.chromaticNumber = n := by
  apply configuration_of_support_family C
  intro _ _ _
  exact color_of_disjoint_starters _ label starters apart fit

end Erdos19Packing
