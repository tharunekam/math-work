import CyclicBranchBits

/-! The parity of the emitted affine branches distinguishes negative drift
from positive drift. Combined with pair-separation this is the exact sign
information used by the weighted orientation objective. -/

noncomputable section

namespace MathFleet.W58.CyclicBranchParity

open MathFleet.W58.FoldedTranscripts
open MathFleet.W58.WeightedFoldedWalk
open MathFleet.W58.EscapeTranscripts
open MathFleet.W58.CyclicBranchBits

def parity : List Event → Bool
  | [] => false
  | e :: es => toggle (parity es) e.output

private def affineMove (e : Event) : Move := ⟨affineRule e.output, e.weight⟩

private theorem affine_matches (es : List Event) : List.Forall₂ Matches (es.map affineMove) es := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    refine .cons ⟨rfl, ?_⟩ ih
    rcases e with ⟨w, b, f⟩
    cases f <;> rfl

private theorem affine_weights (es : List Event) :
    (es.map affineMove).map Move.weight = es.map Event.weight := by
  rw [List.map_map]
  rfl

private theorem affine_difference (es : List Event) (x y : ℝ) :
    walk (es.map affineMove) x - walk (es.map affineMove) y =
      if parity es then -(x-y) else x-y := by
  induction es generalizing x y with
  | nil => rfl
  | cons e es ih =>
    change walk (es.map affineMove) ((affineMove e).act x) -
      walk (es.map affineMove) ((affineMove e).act y) =
      if toggle (parity es) e.output then -(x-y) else x-y
    rw [ih]
    cases h₁ : e.output <;> cases parity es <;>
      simp [affineMove, affineRule, Move.act, toggle, h₁]

theorem finite_parity {es : List Event} {x : ℝ} (ht : FiniteTrace es x x)
    (hn : ¬ SignedSum (es.map Event.weight) 0) : parity es = true := by
  cases h : parity es with
  | true => rfl
  | false =>
    have fixed := (replay (affine_matches es) x x ht).1
    have diff := affine_difference es x 0
    rw [h, fixed] at diff
    change x - walk (es.map affineMove) 0 = x - 0 at diff
    have hz : walk (es.map affineMove) 0 = 0 := by linarith only [diff]
    have hs := walk_zero_signed (es.map affineMove)
    rw [affine_weights, hz] at hs
    exact (hn hs).elim

private theorem telescope (p q r : Bool) :
    toggle (toggle q r) (toggle q p) = toggle p r := by
  cases p <;> cases q <;> cases r <;> rfl

theorem far_parity (as : List FoldedDrift.Letter) (p : Bool) :
    parity (events as p) = toggle p (lastPhase as p) := by
  induction as generalizing p with
  | nil => cases p <;> rfl
  | cons a as ih =>
    change toggle (parity (events as a.negative)) (toggle a.negative p) =
      toggle p (lastPhase as a.negative)
    rw [ih]
    exact telescope _ _ _

theorem drift_signed (as : List FoldedDrift.Letter) :
    SignedSum (as.map FoldedDrift.Letter.weight) (FoldedDrift.drift as) := by
  induction as with
  | nil => exact SignedSum.nil
  | cons a as ih =>
    rcases a with ⟨w, b⟩
    cases b
    · change SignedSum (w :: _) (w + FoldedDrift.drift as)
      simpa only [add_comm] using SignedSum.plus w ih
    · change SignedSum (w :: _) (-w + FoldedDrift.drift as)
      convert SignedSum.minus w ih using 1
      ring

theorem drift_ne_zero (as : List FoldedDrift.Letter)
    (hn : ¬ SignedSum (as.map FoldedDrift.Letter.weight) 0) : FoldedDrift.drift as ≠ 0 := by
  intro h
  have hs := drift_signed as
  rw [h] at hs
  exact hn hs

theorem transcript_parity (as : List FoldedDrift.Letter)
    (hn : ¬ SignedSum (as.map FoldedDrift.Letter.weight) 0) :
    parity (transcript as) = (if FoldedDrift.drift as < 0 then true else false) := by
  by_cases h : FoldedDrift.drift as ≤ 0
  · have hlt : FoldedDrift.drift as < 0 := lt_of_le_of_ne h (drift_ne_zero as hn)
    rw [transcript, dif_pos h, if_pos hlt]
    have ht := emit_trace as (start as h)
    rw [start_fixed] at ht
    apply finite_parity ht
    rw [emit_weights]
    exact hn
  · rw [transcript, dif_neg h, if_neg (not_lt_of_ge (le_of_lt (lt_of_not_ge h))),
        far_parity, phase_closed]
    cases lastPhase as false <;> rfl

#print axioms finite_parity
#print axioms far_parity
#print axioms transcript_parity

end MathFleet.W58.CyclicBranchParity
