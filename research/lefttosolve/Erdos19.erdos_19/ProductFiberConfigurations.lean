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
Coloring a product of equally sized groups of indices with arbitrary colorable
internal supports and pairs between different groups.
-/

open Finset

namespace Erdos19Packing

/-- Index the cliques by a product of two finite abelian group coordinates.
Larger supports must lie in a single fiber of the first coordinate. Each fiber
may choose its own proper coloring by the second coordinate. Cross-fiber pairs
are colored by the coordinate sum of the two endpoints. -/
theorem product_fiber_chromaticNumber {V I G : Type*} [AddCommGroup I] [AddCommGroup G] {n : ℕ}
    (C : Erdos19.EFLConfig V n) (label : Fin n ≃ I × G)
    (heavy : ∀ A ∈ sharedSupports C, 3 ≤ A.card → ∃ i : I, ∀ x ∈ A, (label x).1 = i)
    (inside : I → Finset (Fin n) → G)
    (proper : ∀ i (A) (_ : A ∈ sharedSupports C) (B) (_ : B ∈ sharedSupports C),
      A ≠ B → (∀ x ∈ A, (label x).1 = i) → (∀ y ∈ B, (label y).1 = i) →
      (A ∩ B).Nonempty → inside i A ≠ inside i B) : C.graph.chromaticNumber = n := by
  classical
  apply configuration_of_support_family C
  intro K ranks linear
  let rule (A : Finset (Fin n)) (x : Fin n) (k : I × G) : Prop :=
    (k.1 = (label x).1 + (label x).1 ∧ (∀ z ∈ A, (label z).1 = (label x).1) ∧
      k.2 = inside (label x).1 A) ∨
    ∃ y ∈ A, (label x).1 ≠ (label y).1 ∧ k = label x + label y
  have exists_tag (A : K) : ∃ k, ∀ x ∈ A.val, rule A.val x k := by
    by_cases internal : ∃ i : I, ∀ x ∈ A.val, (label x).1 = i
    · obtain ⟨i,all⟩ := internal
      refine ⟨(i+i, inside i A.val), ?_⟩
      intro x hx
      left
      rw [all x hx]
      exact ⟨rfl,all,rfl⟩
    · have small : A.val.card = 2 := by
        have lo := ranks A.val A.property
        have hi : ¬ 3 ≤ A.val.card := fun h => internal (heavy A.val A.property h)
        omega
      obtain ⟨u,v,ne,support⟩ := card_eq_two.mp small
      have uv : (label u).1 ≠ (label v).1 := by
        intro same
        apply internal
        refine ⟨(label v).1, ?_⟩
        rw [support]
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact same
        · rw [mem_singleton.mp hz]
      refine ⟨label u + label v, ?_⟩
      intro x hx
      rw [support] at hx ⊢
      rcases mem_insert.mp hx with rfl | hx
      · exact Or.inr ⟨v,by simp,uv,rfl⟩
      · obtain rfl := mem_singleton.mp hx
        exact Or.inr ⟨u,by simp,uv.symm,add_comm _ _⟩
  choose tag valid using exists_tag
  refine ⟨fun A => label.symm (tag A), ?_⟩
  intro A B ne meet same
  have equal : tag A = tag B := label.symm.injective same
  obtain ⟨x,hx⟩ := meet
  obtain ⟨ax,bx⟩ := mem_inter.mp hx
  have ar := valid A x ax
  have br := valid B x bx
  rw [← equal] at br
  have diff : A.val ≠ B.val := fun h => ne (Subtype.ext h)
  have clash {k : I × G} {y : Fin n} (diag : k.1 = (label x).1 + (label x).1)
      (offdiag : (label x).1 ≠ (label y).1) (cross : k = label x + label y) : False := by
    have h : (label x).1 + (label x).1 = (label x).1 + (label y).1 :=
      diag.symm.trans (congrArg Prod.fst cross)
    exact offdiag (add_left_cancel h)
  rcases ar with ⟨ad,af,ai⟩ | ⟨y,ay,axy,ac⟩ <;>
    rcases br with ⟨bd,bf,bi⟩ | ⟨z,bz,bxz,bc⟩
  · exact proper _ A.val A.property B.val B.property diff af bf ⟨x,hx⟩ (ai.symm.trans bi)
  · exact clash ad bxz bc
  · exact clash bd axy ac
  · have yz : y = z := label.injective (add_left_cancel (ac.symm.trans bc))
    subst z
    have yx := card_le_one.mp (linear A.val A.property B.val B.property diff)
      y (mem_inter.mpr ⟨ay,bz⟩) x hx
    exact axy (congrArg (fun t => (label t).1) yx.symm)

end Erdos19Packing
