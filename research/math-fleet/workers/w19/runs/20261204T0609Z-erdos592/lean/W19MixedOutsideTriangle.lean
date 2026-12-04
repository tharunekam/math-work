/- SPDX-License-Identifier: Apache-2.0
Exclude outside wins in the actual mixed-height ordered pair game. Heights
are chosen at their causal turns and may differ between the three owners.
The finite owner recursion is based on the accepted Erdős 591 strategy of
@aliuyar1234, OMA commit 618a8ba165fb9d0097808c5bf546444d1790f289.
-/
import W19MixedOutsidePivot
import W19OutsideGraph
namespace W19MixedOutsideTriangle
open W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer
  W19PredictedHeader W19NestedFirstCut W19LateCursorStack W19ControlShape W19MarkedCuts W19WeaveTokens
  W19OutsideAbsorption W19OutsideMiddle W19OutsideAdvance W19OutsideTermination
  W19LimitStagePairs W19OmegaRows W19RememberedPlay W19MixedRootOpening
noncomputable section

structure World where
  f : ℕ→ℕ
  mono : StrictMono f
  P : Option (Carrier×Carrier×Bool)→Prop
  bad : ¬P none
  out : Outside P

def World.triangle (g : World) :=
  ∃ x y z,g.P (some (x,y,false)) ∧ g.P (some (x,z,false)) ∧ g.P (some (y,z,false))

def leftPay (g : World) (d : ℕ) := g.P ∘ bothMap (pack d) id

def two (g : World) (d e : ℕ) : W19MixedOutsidePivot.Game d e :=
  ⟨g.f,g.mono,leftPay g d∘bothMap id (pack e),leftPay g d,leftPay g e,
    g.bad,g.bad,g.bad,fun x y b h => g.out (pack d x) (pack e y) b h,
    fun x y b h => g.out (pack d x) y b h,fun x y b h => g.out (pack e x) y b h⟩

theorem twoTriangle (g : World) (d e : ℕ) (tri : (two g d e).triangle) : g.triangle := by
  obtain ⟨x,y,z,ab,ac,bc⟩ := tri
  exact ⟨pack d x,pack e y,z,ab,ac,bc⟩

theorem plainForce {A : Type} (f : ℕ→ℕ) (Q : Option (A×Carrier×Bool)→Prop) (bad : ¬Q none)
    (p : Script A) (quiet : Plain p) (a : ℕ) (w : PairTurn f Q true p rootChoice a) :
    ∃ x, Force f (fun y => Q (some (x,y,false))) rootChoice := by
  induction p generalizing a with
  | done x => exact ⟨_,finishForce rootChoice _ Q bad f a w⟩
  | cut | architect => exact quiet.elim
  | builder t ih =>
    obtain ⟨i,hi⟩ := (leftTurnBuilder f Q bad rootChoice t a w).exists
    exact ih (f i) (quiet _) _ hi

/-- An owner cannot use a zero quota in a triangle-free outside game:
its complete plain branch produces the same unary neighborhood restriction
on both ends of the untouched original mixed-root edge. -/
theorem zeroQuota (g : World) (floor : ℕ) (rootWin : PairTurn g.f g.P true rootChoice rootChoice floor)
    (d a : ℕ) (wing : PairTurn g.f (leftPay g d) true (node 0 (sub d)) rootChoice a) : g.triangle := by
  obtain ⟨x,nb⟩ := plainForce g.f (leftPay g d) g.bad _ (subFalsePlain (d+1)) a wing
  let U (y : Carrier) := g.P (some (pack d x,y,false))
  have keeps : Keep g.f U rootChoice := choiceTransfer g.f U nb
  have good := retain g.f rootChoice rootChoice true floor g.P U U keeps keeps rootWin
  obtain ⟨y,z,bit,_,_,_,⟨bc,xy,xz⟩,_,_,_,_⟩ := completePairPosition _ _ (fun h => g.bad h.1)
    rootChoice rootChoice floor good
  exact ⟨pack d x,y,z,xy,xz,g.out y z bit bc ▸ bc⟩

theorem positive (g : World) (floor : ℕ) (rootWin : PairTurn g.f g.P true rootChoice rootChoice floor)
    (d n : ℕ) (first : PairTurn g.f (leftPay g d) true (node (n+1) (sub d)) rootChoice d) :
    g.triangle := by
  let L := fun p => PairTurn g.f (leftPay g d) true p rootChoice
  have al : ArchitectStep L := fun _ _ h => h
  obtain ⟨x,_,ab,ac⟩ := W19OutsideRoot.first g.f g.mono L L (leftTurnBuilder g.f (leftPay g d) g.bad rootChoice)
    (leftTurnBuilder g.f (leftPay g d) g.bad rootChoice) al n (n+1) d d d first first
  let Y := PairTurn g.f (leftPay g d) false (x.view false)
  let Y' := fun p => PairTurn g.f g.P true p rootChoice
  have startB : Y rootChoice x.value := ab
  obtain ⟨e,_,ab',bc'⟩ := openBoth g.f g.mono Y Y' (rightTurnBuilder g.f (leftPay g d) g.bad (x.view false))
    (leftTurnBuilder _ _ g.bad _) x.value floor (max x.value floor) startB rootWin
  let ctx := two g d e
  have eb : PairTurn ctx.f ctx.P false (x.view false) (root e) e := (mapRight ..).mpr ab'
  have ec : PairTurn ctx.f ctx.R true (root e) rootChoice e := (mapLeft ..).mpr bc'
  obtain ⟨m,hm⟩ := eb
  obtain ⟨r,hr⟩ := ec
  cases m with
  | zero => exact (rightActiveImpossible ctx.f ctx.P ctx.badP ctx.outP _ _ (subFalsePlain (e+1)) e hm).elim
  | succ m =>
    cases r with
    | zero => exact zeroQuota g floor rootWin e e hr
    | succ r =>
      exact twoTriangle g d e (W19MixedOutsidePivot.middle ctx x m r e x.value e hm ac hr)

theorem outsideTriangle (g : World) (floor : ℕ) (win : PairTurn g.f g.P true rootChoice rootChoice floor) :
    g.triangle := by
  let L := fun p => PairTurn g.f g.P true p rootChoice
  obtain ⟨d,_,first,_⟩ := openBoth g.f g.mono L L (leftTurnBuilder _ _ g.bad _)
    (leftTurnBuilder _ _ g.bad _) floor floor floor win win
  have opening : PairTurn g.f (leftPay g d) true (root d) rootChoice d := (mapLeft ..).mpr first
  obtain ⟨n,hn⟩ := opening
  cases n with
  | zero => exact zeroQuota g floor win d d hn
  | succ n => exact positive g floor win d n hn

theorem outsideExclusion (G : SimpleGraph Carrier) (free : G.CliqueFree 3)
    (f : ℕ→ℕ) (hf : StrictMono f) (floor : ℕ) :
    ¬PairTurn f (W19OutsideGraph.wins G id false) true rootChoice rootChoice floor := by
  intro win
  let g : World := ⟨f,hf,W19OutsideGraph.wins G id false,fun h => h.1,fun _ _ _ h => h.2⟩
  obtain ⟨x,y,z,xy,xz,yz⟩ := outsideTriangle g floor win
  have e1 : G.Adj x y := xy.1
  have e2 : G.Adj x z := xz.1
  have e3 : G.Adj y z := yz.1
  exact G.isIndepSet_neighborSet_of_triangleFree free x e1 e2 e3.ne e3

end
end W19MixedOutsideTriangle
