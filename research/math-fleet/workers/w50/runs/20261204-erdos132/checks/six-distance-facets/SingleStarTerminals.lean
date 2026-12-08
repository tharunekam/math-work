import SingleStarFive
import PackedSubword

namespace Erdos132.SingleStarPrefix

open Erdos132.ReflectedPattern (Certificate digit)
open Erdos132.PackedSubword (accepts)

structure SignedSix where
  k : Nat
  cert : Certificate
  positive : 0<k
  upper : k≤8
  valid : Erdos132.ReflectedPattern.checked 6 k cert=true

inductive Terminal where
  | kept (raw : Nat)
  | rejected (raw : Nat) (piece : SignedSix) (sites colors : Nat)

def Terminal.raw : Terminal → Nat
  | .kept s => s
  | .rejected s _ _ _ => s

def word8 (b : Bank) (s : Nat) : Nat :=
  let old := b.base.foldr (fun c t => c+8*t) 0
  let edges := (List.range 8).flatMap fun i => ((List.range 8).filter fun j => decide (i<j)).map
    fun j => if j=7 then atPin s i else digit 7 old i j
  edges.foldr (fun c t => c+8*t) 0

def Terminal.correct (b : Bank) (allowedStars : List Nat) : Terminal → Bool
  | .kept s => allowedStars.contains s
  | .rejected s p v w => accepts 8 5 6 p.k (word8 b s) p.cert.word v w

def terminalsCorrect (b : Bank) (allowedStars : List Nat) (rows : List Terminal) : Bool :=
  decide (rows.map Terminal.raw=b.finalStars) && rows.all (Terminal.correct b allowedStars)

theorem survives_or_excluded (b : Bank) (ok : checked b=true) (allowedStars : List Nat)
    (rows : List Terminal) (final : terminalsCorrect b allowedStars rows=true)
    (labels : Nat → Nat) (bound : ∀ i,labels i<5)
    (possible : ∀ j<7,pass b (j+1) (path b labels (j+1)) (labels (b.order[j]?.getD 0))=true) :
    path b labels 7∈allowedStars ∨ ∃ p : SignedSix,∃ sites colors,
      accepts 8 5 6 p.k (word8 b (path b labels 7)) p.cert.word sites colors=true := by
  have mem := final_of_checked b ok labels bound possible
  obtain ⟨order,tested⟩ := Bool.and_eq_true_iff.mp final
  have ordering := of_decide_eq_true order
  rw [←ordering] at mem
  obtain ⟨row,hr,equals⟩ := List.mem_map.mp mem
  have good := List.all_eq_true.mp tested row hr
  cases row with
  | kept s =>
    change s=path b labels 7 at equals
    left
    simpa [Terminal.correct,equals] using good
  | rejected s p v w =>
    change s=path b labels 7 at equals
    right
    exact ⟨p,v,w,by simpa only [Terminal.correct,equals] using good⟩

end Erdos132.SingleStarPrefix
#print axioms Erdos132.SingleStarPrefix.survives_or_excluded
