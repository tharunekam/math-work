/- SPDX-License-Identifier: Apache-2.0
Open the currently reached last leaf block, preserving its entire typed return
stack. The two actual choices precede selection of the first child and full plan.
-/
import W19FirstEight
import W19LateHeaderPlayback
namespace W19FinalGate
open W19PlainFinish W19CursorTransfer W19PredictedHeader W19LateCursorStack W19LateControlDigits
  W19LocalChoice W19RecordedOpening W19PrefixLive W19FixedOpenings W19LateTailReplay

theorem openLast {H f lb lk lh rb rk rh} (hf : StrictMono f)
    {L : Observer (Value H) f lb lk lh} {R : Observer (Value H) f rb rk rh}
    {ps ls rs floor} (h : Front L R 1 T ps ls rs floor) :
    ∃ n m ns ms, Exposed lb lk lh ls true n ns ∧ Exposed rb rk rh rs true m ms ∧
      ∀ r rest, headerCount false (r::rest)=n → headerCount true (r::rest)=m →
        Issued L R r (rest::ps) ns ms floor := by
  obtain ⟨up,a,b,z,hp,hz,hl,hr⟩ := h
  obtain ⟨n,m,ns,ms,el,er,place⟩ := child hf L R ls rs up T a b hl hr
  refine ⟨n,m,ns,ms,el,er,?_⟩
  intro r rest h1 h2
  obtain ⟨c,t,ht,cl,cr⟩ := place (r::rest) h1 h2 z
  obtain ⟨k,opt,pk,hi,wl,wr⟩ := enter c up f hf (L.win ns) (R.win ms)
    (L.build ns) (R.build ms) t t t cl cr
  apply issue hf
  refine ⟨k,_,_,opt.getD t,pk.trans (congrArg (List.cons rest) hp),?_,wl,wr⟩
  cases opt with
  | none => exact hz.trans ht.le
  | some v => exact hz.trans (ht.trans (hi v rfl)).le

theorem newRight {K other n hs}
    (e : Exposed true K other [2,0,1,0] true n hs) :
    ∃ k, K≤k ∧ n=k+6 ∧ hs=rightDigits k := by
  cases e with
  | positive raw h =>
    obtain ⟨k,l,r,hk,hl,_⟩ := h
    have he := right_at_last (k:=k) (m:=raw) (future:=l) hl
    subst raw
    exact ⟨k,hk,rfl,rfl⟩

theorem existingLeft {K k n hs}
    (e : Exposed false K (rightDigits k) [2,1,3,1,1,0] true n hs) :
    n=k+2 ∧ hs=leftDigits k := by
  cases e with
  | positive raw h =>
    obtain ⟨v,l,r,_,hl,hr⟩ := h
    have hm := right_at_last (k:=v) (m:=k+5) (future:=r) hr
    have hk : v=k := by omega
    subst v
    have he := left_at_last (k:=k) (n:=raw) (future:=l) hl
    subst raw
    exact ⟨rfl,rfl⟩

theorem countRow (side : Bool) (v u : ℕ) :
    headerCount side (row v u) = if side then v+1 else u+1 := by
  rw [row_eq]
  cases side <;> simp [headerCount,HeaderReader.reads]

theorem prependCounts (side : Bool) (r : HeaderReader) (xs : List HeaderReader) :
    headerCount side (r::xs) = if r.reads side then headerCount side xs+1 else headerCount side xs := by
  cases h : r.reads side <;> simp [headerCount,h]

end W19FinalGate
