/- SPDX-License-Identifier: Apache-2.0
Local states for an actual height-three owner. Each contains the shared physical
cursor, both recorded histories, and the live game residuals at their own floors.
-/
import W19RecordedRoute

namespace W19PrefixLive
open W19ControlShape W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader W19CausalCursor
  W19LateCursorStack W19LocalChoice W19RecordedOpening W19RecordedRoute

abbrev Plans := List (List HeaderReader)

def Front {H f lb lk lh rb rk rh}
    (L : Observer (Value H) f lb lk lh) (R : Observer (Value H) f rb rk rh)
    (d : ℕ) (r : HeaderReader) (ps : Plans) (ls rs : List ℕ) (floor : ℕ) : Prop :=
  ∃ (k : Stack H d) (a b last : ℕ), pending k=ps ∧ floor≤last ∧
    L.win ls ((sub d (r.reads false)).bind (render k false)) a ∧
    R.win rs ((sub d (r.reads true)).bind (render k true)) b

/-- One actual physical leaf, as seen by the owner's two incident games. -/
structure Position (H : ℕ) where
  stack : Stack H 0
  value : ℕ

def Position.script {H} (p : Position H) (b : Bool) := render p.stack b p.value

def signal {A : Type} (b : Bool) (s : Script A) := if b then Script.cut s else s

def Issued {H f lb lk lh rb rk rh}
    (L : Observer (Value H) f lb lk lh) (R : Observer (Value H) f rb rk rh)
    (r : HeaderReader) (ps : Plans) (ls rs : List ℕ) (floor : ℕ) : Prop :=
  ∃ p : Position H, pending p.stack=ps ∧ floor<p.value ∧
    L.win ls (signal (r.reads false) (p.script false)) p.value ∧
    R.win rs (signal (r.reads true) (p.script true)) p.value

theorem first_digit {side K n other} (h : Possible side K [n] other) : n=2 := by
  apply determined (past:=[]) h
  intro k _ _ _
  cases side <;> exact ⟨_,rfl⟩

theorem roots {f : ℕ→ℕ} (hf : StrictMono f) {lb lk lh rb rk rh}
    (L : Observer (Value 3) f lb lk lh) (R : Observer (Value 3) f rb rk rh)
    (a b floor : ℕ) (hl : L.win [] (root 2) a) (hr : R.win [] (root 2) b) :
    Front L R 2 .both [[.both]] [2] [2] floor := by
  obtain ⟨n,m,hn,hm,place⟩ := rootOpen hf L R a b hl hr
  obtain rfl := first_digit hn
  obtain rfl := first_digit hm
  obtain ⟨c,z,hz,cl,cr⟩ := place [.both,.both] rfl rfl floor
  obtain ⟨k,opt,pk,high,wl,wr⟩ := enter c (.root : Stack 3 3) f hf
    (L.win [2]) (R.win [2]) (L.build [2]) (R.build [2]) z z z cl cr
  refine ⟨k,_,_,opt.getD z,pk,?_,wl,wr⟩
  cases opt with
  | none => exact hz.le
  | some t => exact (hz.trans (high t rfl)).le

theorem descend {H f lb lk lh rb rk rh d j} (hf : StrictMono f)
    {L : Observer (Value H) f lb lk lh} {R : Observer (Value H) f rb rk rh}
    (p : Route d j) {r ps ls rs floor}
    (gl : Guarded p false lb lk lh ls r) (gr : Guarded p true rb rk rh rs r)
    (h : Front L R d r ps ls rs floor) :
    Front L R j (lastTag p r) (frames p ps) (history p false r ls) (history p true r rs) floor := by
  obtain ⟨k,a,b,z,hk,hz,hl,hr⟩ := h
  obtain ⟨u,aa,bb,t,hu,ht,wl,wr⟩ := follow hf L R p r k ls rs gl gr a b z hl hr
  exact ⟨u,aa,bb,t,hu.trans (congrArg (frames p) hk),hz.trans ht,wl,wr⟩

theorem issue {H f lb lk lh rb rk rh} (hf : StrictMono f)
    {L : Observer (Value H) f lb lk lh} {R : Observer (Value H) f rb rk rh}
    {r ps ls rs floor} (h : Front L R 0 r ps ls rs floor) :
    Issued L R r ps ls rs floor := by
  obtain ⟨k,a,b,z,hk,hz,hl,hr⟩ := h
  obtain ⟨v,hv,wl,wr⟩ := leafStep k r f hf (L.win ls) (R.win rs)
    (L.build ls) (R.build rs) a b z hl hr
  exact ⟨⟨k,v⟩,hk,hz.trans_lt hv,wl,wr⟩

theorem resume {H f lb lk lh rb rk rh} (hf : StrictMono f)
    (L : Observer (Value H) f lb lk lh) (R : Observer (Value H) f rb rk rh)
    (p : Position H) {d r ps ls rs}
    (found : seek 0 (pending p.stack)=some (d,r,ps))
    (a b floor : ℕ) (hl : L.win ls (p.script false) a) (hr : R.win rs (p.script true) b) :
    Front L R d r ps ls rs floor :=
  next p.stack p.value d r ps found f hf (L.win ls) (R.win rs)
    (L.build ls) (R.build rs) a b floor hl hr

end W19PrefixLive
