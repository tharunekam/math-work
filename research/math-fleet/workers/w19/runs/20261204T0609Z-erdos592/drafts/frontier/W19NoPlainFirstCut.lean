/- SPDX-License-Identifier: Apache-2.0
A winning left first cut cannot leave a completely unmarked physical tail.
This combines the real B/C positive-root handoffs with a left-source
finish and the untouched BC edge; it applies at every finite depth.
-/
import W19FirstFullRound
import W19TurnReversal
namespace W19NoPlainFirstCut
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer
  W19CursorTransfer W19PlainWingFanning W19FirstFullRound W19ControlShape W19TurnReversal

theorem plainTransfer {A : Type} (f : ℕ → ℕ) (x : Script A) (hx : Plain x) : Transfers f x x := by
  intro P h
  induction x with
  | done => exact h
  | cut | architect => exact hx.elim
  | builder t ih => exact h.mono fun n hn => ih _ (hx _) hn

/-- In a triangle-free graph admitting a real unrestricted root/root
winning pair, a genuine positive first switching leaf cannot be the only
remaining source of switches on an otherwise plain left endpoint. -/
theorem noPlainFirstCut (f : ℕ → ℕ) (hf : StrictMono f) (d : ℕ)
    (E : Value (d+1) → Value (d+1) → Prop)
    (nt : ∀ x y z, E x y → E x z → E y z → False)
    (c : ℕ) (bc : PairTurn f (edge E) true (root d) (root d) c)
    (x : Script (Value (d+1))) (hx : Plain x) (a : ℕ) :
    ¬ PairTurn f (edge E) false x (root d) a := by
  intro wing
  have tx := plainTransfer f x hx
  obtain ⟨y,z,b,t,_,_,ty,tz,hp,hq,hr⟩ := fromFirstCut f hf d E nt (edge E) (edge E) (edge E)
    (fun _ h => h) (fun _ h => h) (fun _ h => h) x x tx tx a c wing wing bc
  obtain ⟨u,v,w,_,ab,ac,bc'⟩ := closeAfterLeftPlain f hf (edge E) (edge E) (edge E)
    (fun h => h) (fun h => h) (fun h => h) x hx (y false) (y true) (z false) (z true)
    (ty false true) (tz false true) true b t t t hp hq hr
  exact nt u v w ab ac bc'
end W19NoPlainFirstCut
