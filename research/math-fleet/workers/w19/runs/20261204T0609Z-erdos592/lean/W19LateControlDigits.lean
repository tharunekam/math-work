/- SPDX-License-Identifier: Apache-2.0
Exact Architect histories of the independent late family in actual
increasing depth-three root plays. A live-branch history witness can
be used after a local choice; no unknown future leaf needs predicting.
-/
import W19ShapeCodec
namespace W19LateControlDigits
open W19CursorTransfer W19MarkedCuts W19ControlShape W19ShapeCodec

def block (n : ℕ) : Shape 1 := List.replicate n PUnit.unit

def leftShape (k : ℕ) : List (Shape 2) := [[block 4,block 2],[block 1,block (k+2)]]
def rightShape (k : ℕ) : List (Shape 2) := [[block 2],[block (k+6)]]

def leftDigits (k : ℕ) : List ℕ := [2,1,3,1,1,0,k+1]
def rightDigits (k : ℕ) : List ℕ := [2,0,1,0,k+5]

private theorem blockCount (n : ℕ) : counts 1 (block n)=[n-1] := by
  change ((List.replicate n PUnit.unit).length-1) ::
    (List.replicate n PUnit.unit).flatMap (fun _ => ([] : List ℕ))=[n-1]
  simp

private theorem pairCount (a b : ℕ) : counts 2 [block a,block b]=[1,a-1,b-1] := by
  change 1::(counts 1 (block a)++(counts 1 (block b)++[]))=_
  rw [blockCount,blockCount]
  rfl

private theorem singletonCount (a : ℕ) : counts 2 [block a]=[0,a-1] := by
  change 0::(counts 1 (block a)++[])=_
  rw [blockCount]
  rfl

theorem left_encoded (k : ℕ) :
    (leftShape k).length::(leftShape k).flatMap (counts 2)=leftDigits k := by
  change 2::(counts 2 [block 4,block 2]++(counts 2 [block 1,block (k+2)]++[]))=_
  rw [pairCount,pairCount]
  rfl

theorem right_encoded (k : ℕ) :
    (rightShape k).length::(rightShape k).flatMap (counts 2)=rightDigits k := by
  change 2::(counts 2 [block 2]++(counts 2 [block (k+6)]++[]))=_
  rw [singletonCount,singletonCount]
  rfl

private theorem forget (s : List Event) :
    (s.filter keepControl).filterMap countEvent=s.filterMap countEvent := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    cases e with
    | architect n => exact congrArg (List.cons n) ih
    | builder => exact ih
    | cut => exact ih

/-- The full recorded Architect stream of a genuine increasing play with
a particular parsed skeleton. Builder histories and gaps are unrestricted. -/
theorem rootDigits {s : List Event} {x : Value 3} (h : Reads (root 2) s x)
    (hs : (0::s.filterMap Event.number).Pairwise (·<·))
    {sh : List (Shape 2)} (p : parseRoot 2 (s.filterMap countEvent)=some (sh,[])) :
    s.filterMap countEvent=sh.length::sh.flatMap (counts 2) := by
  obtain ⟨t,_,hp,he⟩ := decodeActualRoot 2 h hs
  have et : t=sh := congrArg Prod.fst (Option.some.inj (hp.symm.trans p))
  subst t
  have hd := congrArg (List.filterMap countEvent) he
  rw [forget] at hd
  change _=sh.length::(sh.flatMap (code 2)).filterMap countEvent at hd
  simpa only [List.filterMap_flatMap,code_counts] using hd

/-- Both words in a successful original pair share one k; the numerical
histories of all their Builder moves can still be unrelated. -/
theorem histories {sx sy : List Event} {x y : Value 3} (k : ℕ)
    (hx : Reads (root 2) sx x) (hy : Reads (root 2) sy y)
    (ix : (0::sx.filterMap Event.number).Pairwise (·<·))
    (iy : (0::sy.filterMap Event.number).Pairwise (·<·))
    (px : parseRoot 2 (sx.filterMap countEvent)=some (leftShape k,[]))
    (py : parseRoot 2 (sy.filterMap countEvent)=some (rightShape k,[])) :
    sx.filterMap countEvent=leftDigits k ∧ sy.filterMap countEvent=rightDigits k :=
  ⟨(rootDigits hx ix px).trans (left_encoded k),(rootDigits hy iy py).trans (right_encoded k)⟩

/-- An honest successful continuation after disclosing the final left
digit forces that digit, even if the rest of its events is unknown. -/
theorem left_at_last {n k : ℕ} {future : List ℕ}
    (h : [2,1,3,1,1,0]++n::future=leftDigits k) : n=k+1 := by
  have a := congrArg (fun xs : List ℕ => xs[6]?) h
  simpa [leftDigits] using a

theorem right_at_last {m k : ℕ} {future : List ℕ}
    (h : [2,0,1,0]++m::future=rightDigits k) : m=k+5 := by
  have a := congrArg (fun xs : List ℕ => xs[4]?) h
  simpa [rightDigits] using a

/-- The right quota is disclosed first in this family's common prefix.
Any later *winning* left choice with a successful extension of the same
promised pair is tied to that actual past digit. -/
theorem agrees_with_past {n m : ℕ} {leftMore rightMore : List ℕ}
    (h : ∃ k, [2,1,3,1,1,0]++n::leftMore=leftDigits k ∧
      [2,0,1,0]++m::rightMore=rightDigits k) : m=n+4 := by
  obtain ⟨k,hl,hr⟩ := h
  rw [left_at_last hl,right_at_last hr]

end W19LateControlDigits
