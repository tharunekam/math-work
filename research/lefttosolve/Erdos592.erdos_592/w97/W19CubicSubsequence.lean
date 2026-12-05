/- SPDX-License-Identifier: Apache-2.0 -/
import W19CubicLocalProfiles

namespace W97CubicSubsequence
open Ordinal Set Erdos591Proof W97CubicForwardProfiles
noncomputable section

/-- It suffices for the finite-error profile hypotheses to hold on an
infinite subsequence of physical word lengths. The independent set produced
is contained entirely in the union of the selected word-length blocks. -/
theorem independent_on_subsequence (G : SimpleGraph Host) (free : G.CliqueFree 3)
    (L : ℕ → ℕ) (inc : StrictMono L)
    (T : ∀ i j, Row (L i) → Row (L j) → Prop)
    (m : ℕ → ℕ) (c : ∀ i, Row (L i) → Fin (m i))
    (same : ∀ i j, i < j → ∀ x x' : Row (L i), c i x = c i x' → ∀ y,
      T i j x y ↔ T i j x' y)
    (forward : ∀ i j, i < j → ∀ x : Row (L i),
      {y : Row (L j) | ¬ (T i j x y ↔ G.Adj (point (L i) x) (point (L j) y))}.Finite)
    (reverseExtra : ∀ i j, i < j → ∀ y : Row (L j),
      {x : Row (L i) | G.Adj (point (L i) x) (point (L j) y) ∧ ¬ T i j x y}.Finite) :
    ∃ S : Set Host, (∀ w ∈ S, w.len ∈ Set.range L) ∧ G.IsIndepSet S ∧ typeLT S = target := by
  classical
  have layer (n : ℕ) : ∃ f : Row n → Row (L n), StrictMono f := by
    apply Erdos591Proof.fit (X := Row n) (Y := Row (L n))
    have hpos : 0 < typeLT Alphabet := zero_lt_one.trans (one_lt_two.trans_le Fact.out)
    calc typeLT (Row n) = (typeLT Alphabet) ^ n := tupleType Alphabet n
         _ ≤ (typeLT Alphabet) ^ (L n) := by
           have hn : (n : Ordinal) ≤ ((L n : ℕ) : Ordinal) := Nat.cast_le.mpr (inc.id_le n)
           simpa only [opow_natCast] using (opow_le_opow_right hpos hn)
         _ = typeLT (Row (L n)) := (tupleType Alphabet (L n)).symm
  choose d hd using layer
  let place (w : Host) : Host := point (L w.len) (d w.len w.letters)
  have hm : StrictMono place := by
    rintro ⟨n,x⟩ ⟨m,y⟩ xy
    rcases (Word.lt_iff _ _).mp xy with h | ⟨e,h⟩
    · exact (Word.lt_iff _ _).mpr (Or.inl (inc h))
    · change n=m at e
      subst m
      exact (Word.lt_iff _ _).mpr (Or.inr ⟨rfl,hd n h⟩)
  let e : Host ↪o Host := OrderEmbedding.ofStrictMono place hm
  let graph := G.comap e
  have free' : graph.CliqueFree 3 := free.comap (SimpleGraph.Embedding.comap e.toEmbedding G).isContained
  let U (i j : ℕ) (x : Row i) (y : Row j) := T i j (d i x) (d j y)
  have hforward i j (h : i < j) (x : Row i) :
      {y : Row j | ¬ (U i j x y ↔ graph.Adj (point i x) (point j y))}.Finite := by
    let p : Row j ↪ Row (L j) := ⟨d j,(hd j).injective⟩
    exact (forward i j h (d i x)).preimage_embedding p
  have hreverse i j (h : i < j) (y : Row j) :
      {x : Row i | graph.Adj (point i x) (point j y) ∧ ¬ U i j x y}.Finite := by
    let p : Row i ↪ Row (L i) := ⟨d i,(hd i).injective⟩
    exact (reverseExtra i j h (d j y)).preimage_embedding p
  obtain ⟨S,ind,full⟩ :=
    W97CubicLocalProfiles.independent_of_locally_finite_forward_profiles graph free' U m
      (fun i x => c i (d i x))
      (fun i j h x x' eq y => same i j h (d i x) (d i x') eq (d j y)) hforward hreverse
  obtain ⟨hI,hord⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e G ind
  refine ⟨e '' S,?_,hI,hord.trans full⟩
  rintro _ ⟨w,_,rfl⟩
  exact ⟨w.len,rfl⟩

end
end W97CubicSubsequence
