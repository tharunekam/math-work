/- SPDX-License-Identifier: Apache-2.0
At every finite height compare genuine physical words by their numerical
transcripts. A strict difference precedes either arbitrary suffix. Uses
the accepted Erdős 591 wordCode induction of @aliuyar1234, upstream
618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19PhysicalTrace
import W19OutsideOrdinal
import W19TwoPart6
namespace W19OrderedTranscript
open Ordinal Erdos591Proof W19OmegaRows W19PhysicalTrace W19OutsideOrdinal
noncomputable section

def code : (d : ℕ) → Nest ℕ d → List ℕ
  | 0,n => [n]
  | d+1,w => w.len :: HeightTwoGame.tokens (code d) w.len w.letters

theorem ordered (d : ℕ) : HeightTwoGame.OrderedCode (code d) := by
  induction d with
  | zero => exact fun _ _ h _ _ => .rel h
  | succ d ih =>
    let : Fact (2≤typeLT (Nest ℕ d)) := ⟨by
      rw [level_type]
      exact (Ordinal.natCast_lt_omega0 2).le.trans (by
        calc (ω : Ordinal.{0}) = ω ^ (1 : Ordinal) := (Ordinal.opow_one _).symm
             _ ≤ rank d := Ordinal.opow_le_opow_right Ordinal.omega0_pos
               (Order.one_le_iff_pos.mpr (Ordinal.opow_pos _ Ordinal.omega0_pos)))⟩
    exact HeightTwoGame.wordCode (code d) ih

private theorem tokens_eq {X Y : Type} (e : X≃Y) (a : X→List ℕ) (b : Y→List ℕ)
    (same : ∀ x,a x=b (e x)) (n : ℕ) (v : W19CursorTransfer.Tuple X n) :
    tupleTokens a n v=HeightTwoGame.tokens b n (tupleEquiv e n v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change a (ofLex v).1 ++ tupleTokens a n (ofLex v).2= b (e (ofLex v).1) ++ _
    rw [same,ih]
    rfl

theorem agrees (d : ℕ) (v : W19CursorTransfer.Value d) : transcript d v=code d (valueEquiv d v) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    exact congrArg (List.cons v.len) (tokens_eq (valueEquiv d) _ _ ih _ v.letters)

theorem comparison (d : ℕ) (v w : W19CursorTransfer.Value d)
    (lt : valueEquiv d v<valueEquiv d w) (s t : List ℕ) :
    List.Lex (·<·) (transcript d v++s) (transcript d w++t) := by
  rw [agrees,agrees]
  exact ordered d _ _ lt s t

end
end W19OrderedTranscript
