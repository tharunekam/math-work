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
import EqualPairsConfigurations

/-!
Reserving heavy-support colors on disjoint families of eligible pairs.
-/

open Finset

namespace W64.PairPalette

/-- Reserve several colors at the same time. Each color must be eligible only on
mutually disjoint pairs. It suffices for at most n pairs to have no reserved
choice, even if the total number of pairs exceeds n. -/
theorem color_with_reserved_matchings {n : ℕ} (P H : Finset (Finset (Fin n)))
    (hn : 8 ≤ n) (pair : ∀ e ∈ P, e.card = 2) (large : ∀ A ∈ H, 3 ≤ A.card)
    (linear : ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).card ≤ 1)
    (c : Finset (Fin n) → Fin n) (inj : Set.InjOn c (H : Set (Finset (Fin n))))
    (reserved : Finset (Fin n))
    (matching : ∀ k ∈ reserved, ∀ e ∈ P, k ∈ supportList H c e →
      ∀ f ∈ P, k ∈ supportList H c f → e ≠ f → Disjoint e f)
    (few : (P.filter fun e => Disjoint reserved (supportList H c e)).card ≤ n) :
    ∃ d : Finset (Fin n) → Fin n, (∀ A ∈ H, d A = c A) ∧
      ∀ e ∈ P ∪ H, ∀ f ∈ P ∪ H, e ≠ f → (e ∩ f).Nonempty → d e ≠ d f := by
  classical
  let Q := P.filter fun e => Disjoint reserved (supportList H c e)
  have sub : Q ⊆ P := filter_subset _ _
  have incl : Q ∪ H ⊆ P ∪ H := union_subset_union_left sub
  obtain ⟨base,keep,proper⟩ := color_at_most_n_pairs Q H hn few (fun e he => pair e (sub he)) large
    (fun e he f hf => linear e (incl he) f (incl hf)) c inj
  have listed := listed_of_support_coloring Q H c (fun e he => pair e (sub he)) large base keep proper
  let choice (e : Finset (Fin n)) := reserved ∩ supportList H c e
  let g (e : Finset (Fin n)) := if h : (choice e).Nonempty then h.choose else base e
  have onQ (e) (he : e ∈ Q) : g e = base e := by
    exact dif_neg (fun h => not_disjoint_iff_nonempty_inter.mpr h (mem_filter.mp he).2)
  have selected (e) (he : e ∈ P) (out : e ∉ Q) : g e ∈ choice e := by
    have h : (choice e).Nonempty := not_disjoint_iff_nonempty_inter.mp
      (fun sep => out (mem_filter.mpr ⟨he,sep⟩))
    rw [show g e = h.choose from dif_pos h]
    exact h.choose_spec
  have noReserved (e) (he : e ∈ Q) : g e ∉ reserved := by
    rw [onQ e he]
    exact fun hr => disjoint_left.mp (mem_filter.mp he).2 hr (listed e he)
  apply assemble_listed_pairs P H c pair large inj g
  · intro e he
    by_cases h : e ∈ Q
    · rw [onQ e h]
      exact listed e h
    · exact (mem_inter.mp (selected e he h)).2
  · intro e he f hf ne meet same
    by_cases eq' : e ∈ Q <;> by_cases fq : f ∈ Q
    · rw [onQ e eq',onQ f fq] at same
      exact proper e (mem_union_left H eq') f (mem_union_left H fq) ne meet same
    · exact noReserved e eq' (same.symm ▸ (mem_inter.mp (selected f hf fq)).1)
    · exact noReserved f fq (same ▸ (mem_inter.mp (selected e he eq')).1)
    · obtain ⟨kr,ke⟩ := mem_inter.mp (selected e he eq')
      have kf := (mem_inter.mp (selected f hf fq)).2
      rw [← same] at kf
      exact not_disjoint_iff_nonempty_inter.mpr meet (matching (g e) kr e he ke f hf kf ne)

end W64.PairPalette
