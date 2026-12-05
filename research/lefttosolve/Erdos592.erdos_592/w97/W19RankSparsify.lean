/- SPDX-License-Identifier: Apache-2.0 -/
import W19UniformRanks
import Mathlib.Data.Set.Finite.Basic

namespace W97RankSparsify
open Ordinal Set

/-- Choose one point per principal cell, preserving the order of the cells,
so that each of a countable family of smaller cuts meets the range finitely. -/
theorem sparsify {I X V : Type} [LinearOrder I] [Countable I]
    [LinearOrder X] [WellFoundedLT X] [Nonempty X] [LinearOrder V] [WellFoundedLT V]
    {a : Ordinal.{0}} (e : I ×ₗ X → V) (he : StrictMono e) (hX : typeLT X = ω ^ a)
    (cut : ℕ → Set V) (small : ∀ n, typeLT (cut n) < ω ^ a) :
    ∃ f : I → V, StrictMono f ∧ (∀ i, ∃ x, f i = e (toLex (i, x))) ∧
      ∀ n, (Set.range f ∩ cut n).Finite := by
  classical
  let := Encodable.ofCountable I
  let code : I ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  let cell (i : I) (x : X) := e (toLex (i, x))
  have chooseIn (i : I) : ∃ x : X, ∀ n, n < code i → cell i x ∉ cut n := by
    have inc : StrictMono (cell i) := fun _ _ h =>
      he (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h⟩))
    obtain ⟨s, _, avoid⟩ := W19UniformRanks.avoidFinite (cell i) inc hX cut small
      (Finset.range (code i))
    let z := Classical.choice ‹Nonempty X›
    exact ⟨s z, fun n hn => avoid z n (Finset.mem_range.mpr hn)⟩
  choose pick safe using chooseIn
  let f (i : I) := cell i (pick i)
  refine ⟨f, fun _ _ h => he (Prod.Lex.lt_iff.mpr (Or.inl h)), fun i => ⟨pick i, rfl⟩, ?_⟩
  intro n
  have finite : {i : I | code i ≤ n}.Finite := (Set.finite_le_nat n).preimage_embedding code
  apply (finite.image f).subset
  rintro _ ⟨⟨i, rfl⟩, hit⟩
  exact ⟨i, le_of_not_gt (fun h => safe i n h hit), rfl⟩

end W97RankSparsify
