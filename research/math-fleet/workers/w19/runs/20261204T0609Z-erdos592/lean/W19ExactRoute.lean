/- SPDX-License-Identifier: Apache-2.0
Replay a finite path of physical headers for two arbitrary fixed digit lists.
Each renewed positive count is checked at its exact position in the record.
-/
import W19ExactChoices
namespace W19ExactRoute
open W19ControlShape W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader
  W19CausalCursor W19LateCursorStack W19RecordedRoute W19ExactChoices W19GlobalTurns
open W19PrefixLive (Plans Position signal)

def Ready {H f lp rp} (L : Lens (Value H) f lp) (R : Lens (Value H) f rp)
    (d : ℕ) (tag : HeaderReader) (ps : Plans) (ls rs : List ℕ) (floor : ℕ) : Prop :=
  ∃ (k : Stack H d) (a b last : ℕ), pending k=ps ∧ floor≤last ∧
    L.win ls ((sub d (tag.reads false)).bind (render k false)) a ∧
    R.win rs ((sub d (tag.reads true)).bind (render k true)) b

def Emitted {f lp rp} (L : Lens V f lp) (R : Lens V f rp)
    (r : HeaderReader) (d : Opened) (floor : ℕ) : Prop :=
  ∃ p : Position 3, pending p.stack=d.plans ∧ floor<p.value ∧
    L.win d.l (signal (r.reads false) (p.script false)) p.value ∧
    R.win d.r (signal (r.reads true) (p.script true)) p.value

def valid (record past : List ℕ) (tag : Bool) (n : ℕ) : Bool :=
  if tag then decide (0<n) && Matches record past (n-1) else decide (n=0)

def allowed {d j} (p : Route d j) (b : Bool) (record past : List ℕ) (tag : HeaderReader) : Bool :=
  match p with
  | .stay => true
  | .down t sib path =>
    valid record past (tag.reads b) (headerCount b (t::sib)) &&
    allowed path b record (heard past (tag.reads b) (headerCount b (t::sib))) t

theorem asNode {H d f rec} (L : Lens (Value H) f rec) (tag : Bool)
    (past : List ℕ) (n : ℕ) (ok : valid rec past tag n=true)
    (up : Stack H (d+1)) (side : Bool) (a : ℕ)
    (h : L.win past ((sub (d+1) tag).bind (render up side)) a) :
    L.win (heard past tag n) ((node n (sub d)).bind (render up side)) a := by
  cases tag with
  | false =>
    have hn : n=0 := of_decide_eq_true ok
    subst n
    exact h
  | true =>
    obtain ⟨pos,matchDigit⟩ := Bool.and_eq_true_iff.mp ok
    have hpos : 0<n := of_decide_eq_true pos
    have h1 := L.choose past (n-1) matchDigit
      (fun m => (node (m+1) (sub d)).bind (render up side)) a h
    have e : n-1+1=n := by omega
    rw [e] at h1
    exact h1

private theorem bindTerminal {A : Type} (p : Script A) : p.bind Script.done=p := by
  induction p with
  | done => rfl
  | cut t ih => exact congrArg Script.cut ih
  | architect t ih => exact congrArg Script.architect (funext ih)
  | builder t ih => exact congrArg Script.builder (funext ih)

theorem roots {f lp rp} (hf : StrictMono f) (L : Lens V f lp) (R : Lens V f rp)
    (t : HeaderReader) (sib : List HeaderReader)
    (ml : Matches lp [] (headerCount false (t::sib))=true)
    (mr : Matches rp [] (headerCount true (t::sib))=true)
    (a b floor : ℕ) (hl : L.win [] (root 2) a) (hr : R.win [] (root 2) b) :
    Ready L R 2 t [sib] [headerCount false (t::sib)] [headerCount true (t::sib)] floor := by
  let plan := t::sib
  let nl := headerCount false plan
  let nr := headerCount true plan
  have cl := L.choose [] nl ml (fun n => node n (sub 2)) a hl
  have cr := R.choose [] nr mr (fun n => node n (sub 2)) b hr
  let k : Stack 3 3 := .root
  obtain ⟨c,z,hi,wl,wr⟩ := openHeader k plan f hf (L.win [nl]) (R.win [nr])
    (L.build [nl]) (R.build [nr]) a b floor
    ((congrArg (fun t => L.win [nl] t a) (bindTerminal (node nl (sub 2)))).mpr cl)
    ((congrArg (fun t => R.win [nr] t b) (bindTerminal (node nr (sub 2)))).mpr cr)
  obtain ⟨u,opt,pu,hopt,w1,w2⟩ := enter c k f hf (L.win [nl]) (R.win [nr])
    (L.build [nl]) (R.build [nr]) z z z wl wr
  refine ⟨u,_,_,opt.getD z,pu,?_,w1,w2⟩
  cases opt with
  | none => exact hi.le
  | some v => exact (hi.trans (hopt v rfl)).le

theorem walk {H d j f lp rp} (hf : StrictMono f) {L : Lens (Value H) f lp} {R : Lens (Value H) f rp}
    (p : Route d j) {tag ps ls rs floor}
    (gl : allowed p false lp ls tag=true) (gr : allowed p true rp rs tag=true)
    (h : Ready L R d tag ps ls rs floor) :
    Ready L R j (lastTag p tag) (frames p ps) (history p false tag ls) (history p true tag rs) floor := by
  induction p generalizing tag ps ls rs with
  | stay => exact h
  | down t sib path ih =>
    obtain ⟨el,gl'⟩ := Bool.and_eq_true_iff.mp gl
    obtain ⟨er,gr'⟩ := Bool.and_eq_true_iff.mp gr
    obtain ⟨up,a,b,z,pk,hz,hl,hr⟩ := h
    let ns := heard ls (tag.reads false) (headerCount false (t::sib))
    let ms := heard rs (tag.reads true) (headerCount true (t::sib))
    obtain ⟨c,total,hi,cl,cr⟩ := openHeader up (t::sib) f hf (L.win ns) (R.win ms)
      (L.build ns) (R.build ms) a b z
      (asNode L _ _ _ el up false a hl) (asNode R _ _ _ er up true b hr)
    obtain ⟨k,opt,pu,ho,wl,wr⟩ := enter c up f hf (L.win ns) (R.win ms)
      (L.build ns) (R.build ms) total total total cl cr
    apply ih gl' gr'
    refine ⟨k,_,_,opt.getD total,pu.trans (congrArg (List.cons sib) pk),?_,wl,wr⟩
    cases opt with
    | none => exact hz.trans hi.le
    | some v => exact hz.trans (hi.trans (ho v rfl)).le

theorem issue {f lp rp} (hf : StrictMono f) {L : Lens V f lp} {R : Lens V f rp}
    {r d floor} (h : Ready L R 0 r d.plans d.l d.r floor) : Emitted L R r d floor := by
  obtain ⟨k,a,b,z,pk,hz,hl,hr⟩ := h
  obtain ⟨v,hv,wl,wr⟩ := leafStep k r f hf (L.win d.l) (R.win d.r) (L.build _) (R.build _)
    a b z hl hr
  exact ⟨⟨k,v⟩,pk,hz.trans_lt hv,wl,wr⟩

end W19ExactRoute
