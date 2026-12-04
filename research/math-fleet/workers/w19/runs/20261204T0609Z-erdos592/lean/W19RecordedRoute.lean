/- SPDX-License-Identifier: Apache-2.0
Descend over any indicated finite list of presently opened headers.
Only fixed digits forced by the two actual pasts may be supplied here;
a route may stop before an unbounded last gate to learn its choices.
-/
import W19RecordedOpening
namespace W19RecordedRoute
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19PredictedHeader W19CausalCursor
  W19LateCursorStack W19LocalChoice W19RecordedOpening

def heard (past : List ℕ) (marked : Bool) (n : ℕ) :=
  if marked then past++[n-1] else past

def Guard (side : Bool) (K : ℕ) (other past : List ℕ) (marked : Bool) (n : ℕ) : Prop :=
  if marked then 0<n ∧ ∀ k t, K≤k → other++t=digits (!side) k →
    ∃ s, past++(n-1)::s=digits side k
  else n=0

theorem known {side K other past marked n hs target}
    (h : Exposed side K other past marked n hs) (g : Guard side K other past marked target) :
    n=target ∧ hs=heard past marked target := by
  cases h with
  | inactive => exact ⟨g.symm,rfl⟩
  | positive u hp =>
    change 0<target ∧ _ at g
    have eq : u=target-1 := determined hp g.2
    exact ⟨by omega, by simp only [heard,if_true,eq]⟩

inductive Route : ℕ → ℕ → Type where
  | stay {d} : Route d d
  | down {d j} (reader : HeaderReader) (siblings : List HeaderReader) (next : Route d j) :
      Route (d+1) j

def lastTag {d j} (p : Route d j) (r : HeaderReader) : HeaderReader :=
  match p with
  | .stay => r
  | .down t _ c => lastTag c t

def frames {d j} (p : Route d j) (rs : List (List HeaderReader)) : List (List HeaderReader) :=
  match p with
  | .stay => rs
  | .down _ sib c => frames c (sib::rs)

def history {d j} (p : Route d j) (b : Bool) (r : HeaderReader) (past : List ℕ) : List ℕ :=
  match p with
  | .stay => past
  | .down t sib c => history c b t (heard past (r.reads b) (headerCount b (t::sib)))

def Guarded {d j} (p : Route d j) (b side : Bool) (K : ℕ) (other past : List ℕ)
    (r : HeaderReader) : Prop :=
  match p with
  | .stay => True
  | .down t sib c =>
    Guard side K other past (r.reads b) (headerCount b (t::sib)) ∧
    Guarded c b side K other (heard past (r.reads b) (headerCount b (t::sib))) t

/-- Consume depth d−j actual headers up to the next indicated child. The
entire ancestor stack persists, along with the exact new per-view
Architect records, two live residuals and a valid current global floor. -/
theorem follow {H d j : ℕ} {f : ℕ→ℕ} (hf : StrictMono f) {lb lk lh rb rk rh}
    (L : Observer (Value H) f lb lk lh) (R : Observer (Value H) f rb rk rh)
    (p : Route d j) (tag : HeaderReader) (k : Stack H d) (ls rs : List ℕ)
    (gl : Guarded p false lb lk lh ls tag) (gr : Guarded p true rb rk rh rs tag)
    (a b floor : ℕ) (hl : L.win ls ((sub d (tag.reads false)).bind (render k false)) a)
    (hr : R.win rs ((sub d (tag.reads true)).bind (render k true)) b) :
    ∃ (k' : Stack H j) (aa bb last : ℕ), pending k'=frames p (pending k) ∧ floor≤last ∧
      L.win (history p false tag ls) ((sub j ((lastTag p tag).reads false)).bind (render k' false)) aa ∧
      R.win (history p true tag rs) ((sub j ((lastTag p tag).reads true)).bind (render k' true)) bb := by
  induction p generalizing tag ls rs a b floor with
  | stay => exact ⟨k,a,b,floor,rfl,le_rfl,hl,hr⟩
  | @down d j t sib p ih =>
    obtain ⟨n,m,ns,ms,el,er,place⟩ := child hf L R ls rs k tag a b hl hr
    obtain ⟨en,es⟩ := known el gl.1
    obtain ⟨em,et⟩ := known er gr.1
    obtain ⟨c,total,hi,cl,cr⟩ := place (t::sib) en.symm em.symm floor
    obtain ⟨tail,opt,hpend,hop,hwl,hwr⟩ := enter c k f hf (L.win ns) (R.win ms)
      (L.build ns) (R.build ms) total total total cl cr
    have hflo : floor≤opt.getD total := by
      cases opt with
      | none => exact hi.le
      | some v => exact (hi.trans (hop v rfl)).le
    subst ns ms
    obtain ⟨u,aa,bb,last,he,hbig,h1,h2⟩ := ih t tail _ _ gl.2 gr.2 _ _ (opt.getD total) hwl hwr
    exact ⟨u,aa,bb,last,he.trans (congrArg (frames p) hpend),hflo.trans hbig,h1,h2⟩

end W19RecordedRoute
