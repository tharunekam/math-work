/- SPDX-License-Identifier: Apache-2.0
Two active positive decorations of a single physical finite-height vertex
can reach a common first leaf cut online. The returned two scripts use the
same partial tuple constructors and transfer every unary forced property
in either direction, including self-transfer. All unknown later cuts
remain in the returned scripts; no bound or terminal profile is selected.
-/
import W19CausalCursor
namespace W19NestedFirstCut
open Filter W19GamePrediction W19PlainFinish W19PlainFinish.Script W19FinishTransfer W19CursorTransfer W19PredictedHeader W19ScriptHeader W19CausalCursor W19MarkedCuts

def ArchitectStep {A : Type} (L : Script A → ℕ → Prop) : Prop :=
  ∀ t a, L (.architect t) a → ∃ n, L (t n) a

private theorem assoc {A B C : Type} (p : Script A) (k : A → Script B)
    (h : B → Script C) : (p.bind k).bind h = p.bind (fun x => (k x).bind h) := by
  induction p with
  | done => rfl
  | cut _ ih => exact congrArg cut ih
  | builder t ih => exact congrArg builder (funext ih)
  | architect t ih => exact congrArg architect (funext ih)

/-- At height zero only one genuinely fresh Builder number is used. At
a positive height, query the two current raw digits independently,
share the first marked child, and recurse there. Every physical unmarked
child before it is filled in common before either continuation advances. -/
theorem classifiedFirstJointCut {B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop) (bl : BuilderStep f L)
    (br : BuilderStep f R) (al : ArchitectStep L) (ar : ArchitectStep R) :
    ∀ (d : ℕ) (k : Value d → Script B) (l : Value d → Script C) (a b floor : ℕ),
    L ((sub d true).bind k) a → R ((sub d true).bind l) b →
    ∃ (tail : Bool → Script (Value d)) (last : ℕ), floor < last ∧
      (∀ i j, Transfers f (tail i) (tail j)) ∧ (∀ i, Plain (tail i) ∨ Mandatory (tail i)) ∧
      L (.cut ((tail false).bind k)) last ∧ R (.cut ((tail true).bind l)) last := by
  intro d
  induction d with
  | zero =>
    intro k l a b floor hl hr
    change L (.builder (fun z => .cut (k z))) a at hl
    change R (.builder (fun z => .cut (l z))) b at hr
    have fresh : ∀ᶠ i in atTop, floor < f i :=
      (eventually_gt_atTop _).mono fun i hi => hi.trans_le (hf.id_le i)
    obtain ⟨i,hi,hl',hr'⟩ := (fresh.and ((bl _ a hl).and (br _ b hr))).exists
    exact ⟨fun _ => .done (f i),f i,hi,fun _ _ _ h => h,fun _ => Or.inl trivial,hl',hr'⟩
  | succ d ih =>
    intro k l a b floor hl hr
    change Word (Value d) → Script B at k
    change Word (Value d) → Script C at l
    obtain ⟨n,hn⟩ := al _ a hl
    obtain ⟨m,hm⟩ := ar _ b hr
    let rem := List.replicate n HeaderReader.first ++ List.replicate m HeaderReader.second
    let plan := HeaderReader.both :: rem
    have nl : headerCount false plan = n+1 := by simp [plan,rem,headerCount,HeaderReader.reads]
    have mr : headerCount true plan = m+1 := by simp [plan,rem,headerCount,HeaderReader.reads]
    have ll : L ((node (headerCount false plan) (sub d)).bind k) a := by rw [nl]; exact hn
    have rr : R ((node (headerCount true plan) (sub d)).bind l) b := by rw [mr]; exact hm
    obtain ⟨xs,t,roles,sorted,hk,hl'⟩ := synchronizeNodes f hf plan (sub d) (sub d)
      (fun p => L (p.bind k)) (fun p => R (p.bind l))
      (fun path n w => bl (fun i => (path i).bind k) n w)
      (fun path n w => br (fun i => (path i).bind l) n w) a b floor ll rr
    have ht := (List.pairwise_cons.mp sorted).1 t (List.mem_append_right _ List.mem_cons_self)
    let initial := NodeCursor.ofHeader (A := Value d) xs t floor sorted
    have startL : L (initial.run false (sub d) k) t := by simpa only [initial,NodeCursor.runOfHeader] using hk
    have startR : R (initial.run true (sub d) l) t := by simpa only [initial,NodeCursor.runOfHeader] using hl'
    have descend {pl : List HeaderReader} (c : NodeCursor (Value d) (Word (Value d)) pl)
        (e : pl = plan) (sl : L (c.run false (sub d) k) t) (sr : R (c.run true (sub d) l) t) :
        ∃ (tail : Bool → Script (Value (d+1))) (last : ℕ), floor < last ∧
          (∀ i j, Transfers f (tail i) (tail j)) ∧ (∀ i, Plain (tail i) ∨ Mandatory (tail i)) ∧
          L (.cut ((tail false).bind k)) last ∧ R (.cut ((tail true).bind l)) last := by
      subst pl
      obtain ⟨outer,opt,hopt,lo,ro⟩ := c.split (sub d) (W19MarkedCuts.subFalsePlain d)
        f hf L R bl br k l t t t sl sr
      have before : floor < opt.getD t := by
        cases opt with
        | none => exact ht
        | some v => exact ht.trans (hopt v rfl)
      obtain ⟨inner,last,hLast,tr,kind,hL,hR⟩ := ih
        (fun x => outer.run false (sub d) (fun g => k (g x)))
        (fun x => outer.run true (sub d) (fun g => l (g x)))
        (opt.getD t) (opt.getD t) (opt.getD t) lo ro
      let stack (b : Bool) (x : Value d) := outer.run b (sub d) (fun g => done (g x))
      let full (b : Bool) : Script (Value (d+1)) := (inner b).bind (stack b)
      have fullBind {D : Type} (side : Bool) (u : Word (Value d) → Script D) :
          (full side).bind u = (inner side).bind (fun x => outer.run side (sub d) (fun g => u (g x))) := by
        calc
          _ = (inner side).bind (fun x => (stack side x).bind u) := assoc (inner side) (stack side) u
          _ = _ := congrArg (Script.bind (inner side)) (funext fun x =>
            runBind outer side (sub d) (fun g => done (g x)) u)
      refine ⟨full,last,before.trans hLast,?_,?_,?_,?_⟩
      · intro i j
        exact bindTransfer (tr i j) (fun x =>
          outer.transfer f i j (fun g => done (g x)) (fun g => done (g x)) (fun _ _ h => h))
      · intro b
        apply bindKind (inner b) (stack b) (kind b)
        rcases outer.kind b with plain|req
        · exact Or.inl (fun x => plain (fun g => done (g x)) (fun _ => trivial))
        · exact Or.inr (fun x => req (fun g => done (g x)))
      · rw [fullBind]; exact hL
      · rw [fullBind]; exact hR
    exact descend initial roles startL startR

theorem firstJointCut {B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (L : Script B → ℕ → Prop) (R : Script C → ℕ → Prop) (bl : BuilderStep f L)
    (br : BuilderStep f R) (al : ArchitectStep L) (ar : ArchitectStep R) :
    ∀ (d : ℕ) (k : Value d → Script B) (l : Value d → Script C) (a b floor : ℕ),
    L ((sub d true).bind k) a → R ((sub d true).bind l) b →
    ∃ (tail : Bool → Script (Value d)) (last : ℕ), floor < last ∧
      (∀ i j, Transfers f (tail i) (tail j)) ∧
      L (.cut ((tail false).bind k)) last ∧ R (.cut ((tail true).bind l)) last := by
  intro d k l a b floor hp hq
  obtain ⟨t,last,clock,tr,_,hl,hr⟩ := classifiedFirstJointCut f hf L R bl br al ar d k l a b floor hp hq
  exact ⟨t,last,clock,tr,hl,hr⟩

/-- At the moment the common vertex makes its first actual cut, both
unrelated opponent scripts receive the turn, on the original f. -/
theorem firstPairHandoff {A B C : Type} (f : ℕ → ℕ) (hf : StrictMono f)
    (P : Option (A × B × Bool) → Prop) (Q : Option (A × C × Bool) → Prop)
    (badP : ¬P none) (badQ : ¬Q none) (y : Script B) (z : Script C)
    (d : ℕ) (k l : Value d → Script A) (a b floor : ℕ)
    (hp : PairTurn f P true ((sub d true).bind k) y a)
    (hq : PairTurn f Q true ((sub d true).bind l) z b) :
    ∃ (tail : Bool → Script (Value d)) (last : ℕ), floor < last ∧
      (∀ i j, Transfers f (tail i) (tail j)) ∧
      PairTurn f P false ((tail false).bind k) y last ∧
      PairTurn f Q false ((tail true).bind l) z last :=
  firstJointCut f hf (fun x => PairTurn f P true x y) (fun x => PairTurn f Q true x z)
    (leftTurnBuilder f P badP y) (leftTurnBuilder f Q badQ z) (fun _ _ h => h)
    (fun _ _ h => h) d k l a b floor hp hq
end W19NestedFirstCut
