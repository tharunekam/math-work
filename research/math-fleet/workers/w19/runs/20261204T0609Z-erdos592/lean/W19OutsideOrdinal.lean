/- SPDX-License-Identifier: Apache-2.0
Identify the physical tuple/word values with the standard nested
well-order, then transport the actual (unlabelled) graph payoff to the
exact diagonal ordinal partition problem.
-/
import W19OutsideGraph
import W19OmegaRows
import W19OrdinalCoreNarrow

namespace W19OutsideOrdinal
open Ordinal W19CursorTransfer W19ControlShape W19PlainFinish W19OutsideGraph
noncomputable section

def tupleEquiv {X Y : Type} (e : X ≃ Y) : (n : ℕ) → Tuple X n ≃ Erdos591Proof.Tuple Y n
  | 0 => Equiv.refl _
  | n+1 => e.prodCongr (tupleEquiv e n)

def wordEquiv {X Y : Type} (e : X ≃ Y) : Word X ≃ Erdos591Proof.Word Y where
  toFun x := ⟨x.len,tupleEquiv e x.len x.letters⟩
  invFun x := ⟨x.len,(tupleEquiv e x.len).symm x.letters⟩
  left_inv := fun ⟨_,_⟩ => congrArg (Word.mk _) ((tupleEquiv e _).symm_apply_apply _)
  right_inv := fun ⟨_,_⟩ => congrArg (Erdos591Proof.Word.mk _) ((tupleEquiv e _).apply_symm_apply _)

def valueEquiv : (H : ℕ) → Value H ≃ W19OmegaRows.Nest ℕ H
  | 0 => Equiv.refl _
  | H+1 => wordEquiv (valueEquiv H)

/-- This second identification is an order isomorphism, using the nested
word order. The first identification preserves each finite tuple and arity. -/
def ordinalIso (H : ℕ) : W19OmegaRows.Nest ℕ H ≃o (W19OmegaRows.rank H).ToType :=
  OrderIso.ofRelIsoLT (Ordinal.type_eq.mp
    (show typeLT (W19OmegaRows.Nest ℕ H)=typeLT (W19OmegaRows.rank H).ToType by
      rw [Ordinal.type_toType,W19OmegaRows.level_type])).some

def vertex (H : ℕ) : Value H ≃ (W19OmegaRows.rank H).ToType :=
  (valueEquiv H).trans (ordinalIso H).toEquiv

/-- A counterexample graph on the exact ordinal carrier automatically
excludes the real outside game and sends each actual unmarked edge win
to an inside win after thinning. No prior root-winning assumption enters
the equivalence with failure of the ordinal partition relation. -/
theorem countergraph_iff (d : ℕ) :
    ¬ OrdinalCardinalRamsey (W19OmegaRows.rank (d+1)) (W19OmegaRows.rank (d+1)) 3 ↔
    ∃ G : SimpleGraph (W19OmegaRows.rank (d+1)).ToType, G.CliqueFree 3 ∧
      (∀ I : Set (W19OmegaRows.rank (d+1)).ToType,
        G.IsIndepSet I → typeLT I ≠ W19OmegaRows.rank (d+1)) ∧
      ∀ (f : ℕ → ℕ), StrictMono f → ∀ floor : ℕ,
        (¬ PairTurn f (wins G (vertex (d+1)) false) true (root d) (root d) floor) ∧
        (PairTurn f (edge G (vertex (d+1))) true (root d) (root d) floor →
          ∃ h : ℕ → ℕ, StrictMono h ∧
            PairTurn (f∘h) (wins G (vertex (d+1)) true) true (root d) (root d) floor) := by
  classical
  rw [W19OrdinalCoreNarrow.ordinalCardinalRamsey_triangle_iff]
  constructor
  · intro h
    obtain ⟨G,fail⟩ := Classical.not_forall.mp h
    obtain ⟨free,noCopy⟩ := Classical.not_imp.mp fail
    exact ⟨G,free,(fun I independent full => noCopy ⟨I,independent,full⟩),
      fun f hf floor => ⟨outsideExclusion G free _ f hf floor,thinInside G free _ f hf floor⟩⟩
  · rintro ⟨G,free,noCopy,_⟩ h
    obtain ⟨I,independent,full⟩ := h G free
    exact noCopy I independent full

end
end W19OutsideOrdinal
