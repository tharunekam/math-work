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
import CrossingColor
import TwoTransversalAssembly
import ForestConfigurations

/-!
Coloring configurations with two larger supports meeting every pair.
-/

open Finset

namespace W64.PairPalette

/-- Two heavy transversals allow every injective coloring of the heavy supports
to extend, regardless of how many pairs there are. -/
theorem color_two_transversals {n : ℕ} (P H : Finset (Finset (Fin n)))
    (c : Finset (Fin n) → Fin n)
    (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    {B C : Finset (Fin n)} (hB : B ∈ H) (hC : C ∈ H) (distinct : B ≠ C)
    (hitB : ∀ e ∈ P, (e ∩ B).card = 1) (hitC : ∀ e ∈ P, (e ∩ C).card = 1) :
    ∃ d : Finset (Fin n) → Fin n, (∀ A ∈ H, d A = c A) ∧
      ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).Nonempty → d e ≠ d f := by
  apply color_two_transversal_of_crossing P H c pair large linear inj hB hC distinct hitB hitC
  intro T sub cross
  have incl : T ∪ H ⊆ P ∪ H := union_subset_union_left sub
  exact color_all_crossing_pairs T H c (fun e he => pair e (sub he)) large
    (fun e he f hf => linear e (incl he) f (incl hf)) hB hC cross

end W64.PairPalette

namespace Erdos19Packing

/-- The heavy supports fit in the available palette, and two distinct heavy
supports each meet every pair. -/
def TwoTransversalCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  let K := sharedSupports C
  let P := K.filter (fun A => A.card = 2)
  let H := K.filter (fun A => 3 ≤ A.card)
  H.card ≤ n ∧ ∃ B ∈ H, ∃ D ∈ H, B ≠ D ∧
    ∀ e ∈ P, (e ∩ B).Nonempty ∧ (e ∩ D).Nonempty

/-- The full graph has chromatic number n when its support family has two
heavy transversals and at most n heavy supports. -/
theorem two_transversal_chromaticNumber {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n)
    (covered : TwoTransversalCovered C) : C.graph.chromaticNumber = n := by
  classical
  apply configuration_of_support_family C
  intro _ ranks linear
  let K := sharedSupports C
  let P := K.filter (fun A => A.card = 2)
  let H := K.filter (fun A => 3 ≤ A.card)
  obtain ⟨cap, B, hB, D, hD, ne, hits⟩ := covered
  have whole : P ∪ H = K := pair_heavy_union K ranks
  have lin : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1 := by
    rw [whole]
    exact linear
  have pair : ∀ e ∈ P, e.card = 2 := fun _ h => (mem_filter.mp h).2
  have large : ∀ A ∈ H, 3 ≤ A.card := fun _ h => (mem_filter.mp h).2
  have hn : 0 < n := lt_of_lt_of_le (card_pos.mpr ⟨B, hB⟩) cap
  obtain ⟨c, inj⟩ := exists_heavy_injection H cap ⟨0,hn⟩
  have one (e) (he : e ∈ P) (A) (hA : A ∈ H) (hit : (e ∩ A).Nonempty) :
      (e ∩ A).card = 1 := by
    have ea : e ≠ A := by
      intro eqn
      have := pair e he
      have := large A hA
      subst A
      omega
    have upper := lin e (mem_union_left _ he) A (mem_union_right _ hA) ea
    have lower := card_pos.mpr hit
    omega
  obtain ⟨d, _, good⟩ := W64.PairPalette.color_two_transversals P H c pair large lin inj hB hD ne
    (fun e he => one e he B hB (hits e he).1) (fun e he => one e he D hD (hits e he).2)
  rw [whole] at good
  exact ⟨fun A => d A.val, fun A B ne => good A.val A.property B.val B.property
    (fun h => ne (Subtype.ext h))⟩

end Erdos19Packing
