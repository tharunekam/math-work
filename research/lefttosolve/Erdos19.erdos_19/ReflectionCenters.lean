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
import TranslationConfigurations

/-!
Allow fixed points in a reflection coloring of an EFL configuration when each center belongs to at most one support using it.
-/

namespace Erdos19Packing

open Finset

/-- Centrally symmetric supports of odd and even sizes can also be combined.
At each point x, at most one support through x may use center sum 2x.
Every other potential collision supplies a common second point by reflection.
This is the distinct-center condition in group coordinates. -/
theorem reflection_centers_chromaticNumber {V G : Type*} [AddCommGroup G] {n : ℕ}
    (C : Erdos19.EFLConfig V n) (label : Fin n ≃ G)
    (tag : Finset (Fin n) → G)
    (symmetric : ∀ A ∈ sharedSupports C, ∀ x ∈ A, label.symm (tag A - label x) ∈ A)
    (centers : ∀ x : Fin n, ∀ A ∈ sharedSupports C, x ∈ A → tag A = label x + label x →
      ∀ B ∈ sharedSupports C, x ∈ B → tag B = label x + label x → A = B) :
    C.graph.chromaticNumber = n := by
  classical
  apply configuration_of_support_family C
  intro _ _ linear
  refine ⟨fun A => label.symm (tag A.val), ?_⟩
  intro A B ne meet same
  have eqTag : tag A.val = tag B.val := label.symm.injective same
  obtain ⟨x, hx⟩ := meet
  obtain ⟨ax, bx⟩ := mem_inter.mp hx
  let y := label.symm (tag A.val - label x)
  have ay : y ∈ A.val := symmetric A.val A.property x ax
  have by' : y ∈ B.val := by
    simpa only [y, eqTag] using symmetric B.val B.property x bx
  have diff : A.val ≠ B.val := fun h => ne (Subtype.ext h)
  have xy := card_le_one.mp (linear A.val A.property B.val B.property diff)
    y (mem_inter.mpr ⟨ay,by'⟩) x hx
  have center : tag A.val = label x + label x := by
    apply sub_eq_iff_eq_add.mp
    simpa only [y, label.apply_symm_apply] using congrArg label xy
  exact diff (centers x A.val A.property ax center B.val B.property bx (eqTag.symm.trans center))

end Erdos19Packing
