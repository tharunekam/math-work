/- SPDX-License-Identifier: Apache-2.0
A mask itinerary on three actual finite physical trees, with both incident
turns and the early C finish legal, compiles to the existing fixed-word
interpreter. Its static hypotheses contain no instruction success tests.
-/
import W19OwnerTraversal
import W19ExactWord
namespace W19TreeScheduleCertificate
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19GlobalTurns
  W19ExactEmissions W19ExactBoard W19ExactWord W19ExactChoices
open W19ClockTraps (Owner Clocks advance)
open W19PhysicalRecordTable (digits)

inductive State where
  | waiting (tree : Tree)
  | opened (cur : Cursor)

def proposal : State → Option W19OwnerTraversal.Move
  | .waiting [] => none
  | .waiting (x::xs) => some (first x xs)
  | .opened c => next c

def Agrees (lp rp : List ℕ) : State → Option Opened → Prop
  | .waiting tree,none => lp=record false tree ∧ rp=record true tree
  | .opened c,some x => Fits lp rp x c
  | _,_ => False

private theorem emitted {lp rp st data m} (h : Agrees lp rp st data)
    (s : proposal st=some m) : ∃ out, fire data m.cmd m.mask lp rp=some out ∧
      Agrees lp rp (.opened m.dest) (some out) := by
  cases st with
  | waiting tree =>
    cases data with
    | some => contradiction
    | none =>
      cases tree with
      | nil => contradiction
      | cons v vs =>
        obtain rfl := Option.some.inj s
        exact firstFires v vs lp rp h.1 h.2
  | opened c =>
    cases data with
    | none => contradiction
    | some x => exact nextFires lp rp x c h s

structure World where
  a : State
  b : State
  c : State
  counts : Clocks

def seat (s : World) : Owner → State
  | .a => s.a | .b => s.b | .c => s.c

def turn (n : Clocks) : Owner → Prop
  | .a => leftNow n.ab=true ∧ leftNow n.ac=true
  | .b => leftNow n.ab=false ∧ leftNow n.bc=true
  | .c => leftNow n.ac=false ∧ leftNow n.bc=false

def update (s : World) (o : Owner) (m : W19OwnerTraversal.Move) : World :=
  let clocks := advance s.counts ⟨o,m.mask.reads false,m.mask.reads true⟩
  match o with
  | .a => ⟨.opened m.dest,s.b,s.c,clocks⟩
  | .b => ⟨s.a,.opened m.dest,s.c,clocks⟩
  | .c => ⟨s.a,s.b,.opened m.dest,clocks⟩

abbrev Key := Owner × HeaderReader

/-- A physical preorder interleaving, terminated once both C clocks hand
the turn to C, all three owners have appeared, and C exhausted every node. -/
inductive Ordered : World → List Key → Prop
  | finish {x y clocks} (ready : leftNow clocks.ac=false ∧ leftNow clocks.bc=false) :
      Ordered ⟨.opened x,.opened y,.opened ⟨[],[],[]⟩,clocks⟩ []
  | emit {s o m tail} (ready : turn s.counts o) (leaf : proposal (seat s o)=some m)
      (rest : Ordered (update s o m) tail) : Ordered s ((o,m.mask)::tail)

def Aligned (lp rp : List ℕ) (s : World) (b : Board) : Prop :=
  Agrees lp lp s.a b.a ∧ Agrees rp lp s.b b.b ∧ Agrees rp rp s.c b.c ∧ b.counts=s.counts

def key (e : W19ExactBoard.Event) : Key := (e.owner,e.reader)

private theorem advanceBoard {lp rp s b o m} (h : Aligned lp rp s b) (owns : turn s.counts o)
    (leaf : proposal (seat s o)=some m) :
    ∃ v, step lp rp b ⟨o,m.mask,m.cmd⟩=some v ∧ Aligned lp rp (update s o m) v := by
  obtain ⟨ha,hb,hc,clock⟩ := h
  cases o with
  | a =>
    obtain ⟨p,yes,rel⟩ := emitted ha leaf
    exact ⟨put b .a m.mask p,by simp [step,clock,owns.1,owns.2,yes],
      rel,hb,hc,by simp [put,update,clock]⟩
  | b =>
    obtain ⟨p,yes,rel⟩ := emitted hb leaf
    exact ⟨put b .b m.mask p,by simp [step,clock,owns.1,owns.2,yes],
      ha,rel,hc,by simp [put,update,clock]⟩
  | c =>
    obtain ⟨p,yes,rel⟩ := emitted hc leaf
    exact ⟨put b .c m.mask p,by simp [step,clock,owns.1,owns.2,yes],
      ha,hb,rel,by simp [put,update,clock]⟩

private theorem openedAgrees {lp rp c state} (h : Agrees lp rp (.opened c) state) :
    ∃ x,state=some x ∧ Fits lp rp x c := by
  cases state with
  | none => contradiction
  | some x => exact ⟨_,rfl,h⟩

theorem compile {s keys} (order : Ordered s keys) (lp rp : List ℕ) (board : Board)
    (h : Aligned lp rp s board) :
    ∃ es last, es.map key=keys ∧ run lp rp board es=some last ∧ closing last=true := by
  induction order generalizing board with
  | @finish x y clocks ready =>
    obtain ⟨ha,hb,hc,e⟩ := h
    obtain ⟨p,ep,_⟩ := openedAgrees ha
    obtain ⟨q,eq,_⟩ := openedAgrees hb
    obtain ⟨r,er,fit⟩ := openedAgrees hc
    exact ⟨[],board,rfl,rfl,by simp [closing,ep,eq,er,e,ready.1,ready.2,fit.1,plans]⟩
  | @emit s o m tail owns leaf rest ih =>
    obtain ⟨b,ok,rel⟩ := advanceBoard h owns leaf
    obtain ⟨es,last,shape,run',end'⟩ := ih b rel
    exact ⟨⟨o,m.mask,m.cmd⟩::es,last,congrArg (List.cons (o,m.mask)) shape,by
      simp [run,ok,run'],end'⟩

def initialWorld (x y z : Tree) : World := ⟨.waiting x,.waiting y,.waiting z,⟨0,0,0⟩⟩

/-- A static physical certificate requires exactly the two projected
records in each incident game. Lengths, local quota sizes, gap profile
lengths and the number of scheduled physical moves have no upper bound. -/
theorem acceptsSchedule (x y z : Tree) (L R : List ℕ) (keys : List Key)
    (aL : digits (table false x)=L) (aR : digits (table true x)=L)
    (bL : digits (table false y)=R) (bR : digits (table true y)=L)
    (cL : digits (table false z)=R) (cR : digits (table true z)=R)
    (order : Ordered (initialWorld x y z) keys) :
    ∃ es, es.map key=keys ∧ accepts L R es=true := by
  have rel : Aligned L R (initialWorld x y z) start :=
    ⟨⟨(record_eq false x).trans aL |>.symm,(record_eq true x).trans aR |>.symm⟩,
     ⟨(record_eq false y).trans bL |>.symm,(record_eq true y).trans bR |>.symm⟩,
     ⟨(record_eq false z).trans cL |>.symm,(record_eq true z).trans cR |>.symm⟩,rfl⟩
  obtain ⟨es,last,shape,run',end'⟩ := compile order L R start rel
  exact ⟨es,shape,by simp [accepts,run',end']⟩

theorem triangle (g : Family) (x y z : Tree) (keys : List Key)
    (aL : digits (table false x)=g.leftRecord) (aR : digits (table true x)=g.leftRecord)
    (bL : digits (table false y)=g.rightRecord) (bR : digits (table true y)=g.leftRecord)
    (cL : digits (table false z)=g.rightRecord) (cR : digits (table true z)=g.rightRecord)
    (order : Ordered (initialWorld x y z) keys) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨es,_,ok⟩ := acceptsSchedule x y z _ _ keys aL aR bL bR cL cR order
  exact certificate g es ok floor win
end W19TreeScheduleCertificate
