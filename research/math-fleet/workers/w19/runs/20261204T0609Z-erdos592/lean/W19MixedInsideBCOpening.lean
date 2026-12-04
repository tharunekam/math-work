/- SPDX-License-Identifier: Apache-2.0
Initialize the first B/C alternation on the literal mixed-height roots.
Graph edges keep their original payoff, with each opened owner's physical
height chosen simultaneously on its two incident pair games.
-/
import W19MixedInsideBC
namespace W19MixedInsideBCOpening
open W19PlainFinish W19PlainFinish.Script W19GamePrediction W19CursorTransfer W19MarkedCuts
  W19ControlShape W19LimitStagePairs W19OmegaRows W19RememberedPlay W19MixedRootOpening
  W19FinishTransfer W19OutsideMiddle W19OutsideAdvance W19LateCursorStack W19MixedInsideBC
  W19MixedUnaryInside W19PredictedHeader W19NestedFirstCut
noncomputable section

abbrev row {A} (G : SimpleGraph Carrier) (j : A→Carrier) (e : ℕ) :=
  atVertex G j ∘ bothMap id (pack e)

/-- B is open and its common leaf has been played. C is still the
initial mixed-height Builder if B hit the pivot on its first cut. In the
other case C has a real physical port at its own later chosen height. -/
def Reached {A} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (j : A→Carrier) (x x' : Script A)
    (floor : ℕ) :=
  ∃ e>floor,
    (∃ (b : Mark (e+1)) (ac : ℕ), e<b.value ∧ After (pending b.stack).flatten ∧ Plain (b.view false) ∧
      PairTurn f (row G j e) true x (b.view true) b.value ∧
      PairTurn f (atVertex G j) false x' rootChoice ac ∧
      PairTurn f (atVertex G (pack e)) false (b.view false) rootChoice b.value) ∨
    ∃ d>e,Finished f (row G j e) (row G j d) (row G (pack e) d) x x' d

theorem openC {A} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (hf : StrictMono f) (j : A→Carrier)
    (x x' : Script A) (e : ℕ) (b : Mark (e+1)) (phase : Before (pending b.stack).flatten)
    (ac lower : ℕ) (p : PairTurn f (row G j e) false x (b.view true) b.value)
    (q : PairTurn f (atVertex G j) false x' rootChoice ac)
    (r : PairTurn f (atVertex G (pack e)) false (b.view false) rootChoice b.value) :
    ∃ d>lower,Finished f (row G j e) (row G j d) (row G (pack e) d) x x' d := by
  let U := PairTurn f (atVertex G (pack e)) false (b.view false)
  let V := PairTurn f (atVertex G j) false x'
  obtain ⟨d,gt,r',q'⟩ := openBoth f hf U V (rightTurnBuilder _ _ (fun h=>h.1) _)
    (rightTurnBuilder _ _ (fun h=>h.1) _) b.value ac (max lower (max ac b.value)) r q
  have rb : PairTurn f (row G (pack e) d) false (b.view false) (root d) d := (mapRight ..).mpr r'
  have qa : PairTurn f (row G j d) false x' (root d) d := (mapRight ..).mpr q'
  obtain ⟨n,hn⟩ := rb
  obtain ⟨m,hm⟩ := qa
  cases n with
  | zero =>
    exact (mandatoryBlocksPlain f _ (fun h=>h.1) (fun _ _ _ h=>h.2) _ (mandatoryBefore b phase)
      _ (subFalsePlain (d+1)) d hn).elim
  | succ n =>
    let L := PairTurn f (row G (pack e) d) false (b.view false)
    let R := PairTurn f (row G j d) false x'
    have aL : ArchitectStep L := fun _ _ h=>h
    obtain ⟨c,_,r'',q''⟩ := W19OutsideRoot.first f hf L R
      (rightTurnBuilder _ _ (fun h=>h.1) _) (rightTurnBuilder _ _ (fun h=>h.1) _)
      aL n m d d d hn hm
    exact ⟨d,(le_max_left ..).trans_lt gt,alternate f hf _ _ _ (fun h=>h.1) (fun h=>h.1)
      (fun h=>h.1) (fun _ _ _ h=>h.2) x x' b c phase b.value c.value c.value d p q'' r''⟩

/-- From a genuine simultaneous A handoff with a further mandatory A
cut, execute the whole first B/C region against the original BC win. -/
theorem opening {A} (G : SimpleGraph Carrier) (f : ℕ→ℕ) (hf : StrictMono f) (j : A→Carrier)
    (x x' : Script A) (must : Mandatory x) (a a' c floor : ℕ)
    (ab : PairTurn f (atVertex G j) false x rootChoice a)
    (ac : PairTurn f (atVertex G j) false x' rootChoice a')
    (bc : PairTurn f (mixedPay G) true rootChoice rootChoice c) : Reached G f j x x' floor := by
  let L := fun v => PairTurn f (mixedPay G) true v rootChoice
  let T := PairTurn f (atVertex G j) false x
  obtain ⟨e,gt,bc',ab'⟩ := openBoth f hf L T (leftTurnBuilder _ _ (fun h=>h.1) _)
    (rightTurnBuilder _ _ (fun h=>h.1) _) c a (max floor (max a (max a' c))) bc ab
  have p : PairTurn f (row G j e) false x (root e) e := (mapRight ..).mpr ab'
  have r : PairTurn f (atVertex G (pack e)) true (root e) rootChoice e := (mapLeft ..).mpr bc'
  obtain ⟨n,hn⟩ := r
  obtain ⟨m,hm⟩ := p
  cases n with
  | zero => exact (noPlainOpening f _ (fun h=>h.1) (fun _ _ _ h=>h.2)
      _ (subFalsePlain (e+1)) e hn).elim
  | succ n =>
    cases m with
    | zero => exact (mandatoryBlocksPlain f _ (fun h=>h.1) (fun _ _ _ h=>h.2)
        _ must _ (subFalsePlain (e+1)) e hm).elim
    | succ m =>
      let U := fun v => PairTurn f (atVertex G (pack e)) true v rootChoice
      let V := PairTurn f (row G j e) false x
      have au : ArchitectStep U := fun _ _ h=>h
      have av : ArchitectStep V := fun _ _ h=>h
      let top : Stack (e+1) (e+1) := .root
      have bu : U ((sub (e+1) true).bind (render top false)) e := by
        change U ((sub (e+1) true).bind done) _
        rw [W19OutsideRoot.bindDone]
        exact ⟨n,hn⟩
      have bv : V ((sub (e+1) true).bind (render top true)) e := by
        change V ((sub (e+1) true).bind done) _
        rw [W19OutsideRoot.bindDone]
        exact ⟨m,hm⟩
      obtain ⟨b,joint,be,phase,rb,pb⟩ := W19OutsideMiddleStep.descendJoint f hf U V
        (leftTurnBuilder _ _ (fun h=>h.1) _) (rightTurnBuilder _ _ (fun h=>h.1) _) au av
        (e+1) top ⟨0,rfl⟩ e e e bu bv
      refine ⟨e,(le_max_left ..).trans_lt gt,?_⟩
      cases joint with
      | true => exact Or.inl ⟨b,a',be,phase,W19OutsidePivot.plain_of_silent _ _ (silentAfter _ phase) _,pb,ac,rb⟩
      | false => exact Or.inr (openC G f hf j x x' e b phase a' e pb ac rb)

end
end W19MixedInsideBCOpening
