/- SPDX-License-Identifier: Apache-2.0
An interleaved pair of fixed gap profiles without a strict isolated peak
is realized by the actual triangle game. Assign to each covered physical gap
the minimum of its two neighboring prescribed maxima.
-/
import W19InterlacedTriangle
namespace W19NoPeakTriangle
open W19AlignedPhysicalTrees W19GapDeletionTriangle W19LeafTape W19InterlacedTriangle
  W19GapSchedule W19ExactChoices W19ExactWord
abbrev Link := Height × Height

/-- Interleave x, Y₀, X₁, Y₁, X₂, ... . Each internal position, including
each Y, must be no larger than one of its two immediate neighbors. -/
def Compatible (prev : Option Height) (x : Height) : List Link → Prop
  | [] => True
  | (y,v)::ls => (∀ u∈prev,val x≤max (val u) (val y)) ∧
      val y≤max (val x) (val v) ∧ Compatible (some y) v ls

def cap (h j : Height) : Height := if val h≤val j then h else j

private theorem onPair (p x q : Height) (high : val x≤max (val p) (val q)) :
    joinHeight (cap x p) (cap x q)=x := by
  cases p <;> cases x <;> cases q <;> first | rfl | contradiction

private theorem outerL (a b : Height) : joinHeight a (cap a b)=a := by cases a <;> cases b <;> rfl
private theorem outerR (a b : Height) : joinHeight (cap a b) a=a := by cases a <;> cases b <;> rfl
private theorem capSwap (a b : Height) : cap a b=cap b a := by cases a <;> cases b <;> rfl

private def low (p : Option Height) (x : Height) := p.elim x (fun y => cap x y)
private def high (x : Height) : List Link → Height
  | [] => x
  | (y,_)::_ => cap x y

private def rest : List Link → List Pair
  | [] => []
  | (y,z)::ls => (cap z y,high z ls)::rest ls

private theorem leftRecover (prev : Option Height) (x : Height) (ls : List Link) (ok : Compatible prev x ls) :
    lefts ((low prev x,high x ls)::rest ls)=x::ls.map Prod.snd := by
  induction ls generalizing prev x with
  | nil =>
    change [joinHeight (low prev x) x]=[x]
    cases prev with
    | none => cases x <;> rfl
    | some p => exact congrArg (fun v => [v]) (outerR x p)
  | cons v ls ih =>
    obtain ⟨y,z⟩ := v
    obtain ⟨bound,_,more⟩ := ok
    change joinHeight (low prev x) (cap x y) :: lefts ((cap z y,high z ls)::rest ls)=_
    have tail := ih (some y) z more
    change lefts ((cap z y,high z ls)::rest ls)=_ at tail
    rw [tail]
    apply congrArg (fun v => v::z::ls.map Prod.snd)
    cases prev with
    | none => exact outerL x y
    | some p => exact onPair p x y (bound p rfl)

private theorem rightRecover (prev : Option Height) (x : Height) (ls : List Link) (ok : Compatible prev x ls) :
    across (high x ls) (rest ls)=ls.map Prod.fst := by
  induction ls generalizing prev x with
  | nil => rfl
  | cons v ls ih =>
    obtain ⟨y,z⟩ := v
    obtain ⟨_,bound,more⟩ := ok
    change joinHeight (cap x y) (cap z y)::across (high z ls) (rest ls)=_
    rw [ih (some y) z more,capSwap x y,capSwap z y,onPair x y z bound]
    rfl

theorem reconstruct (x : Height) (ls : List Link) (ok : Compatible none x ls) :
    ∃ a b ps, lefts ((a,b)::ps)=x::ls.map Prod.snd ∧ across b ps=ls.map Prod.fst :=
  ⟨x,high x ls,rest ls,leftRecover none x ls ok,rightRecover none x ls ok⟩

private theorem necessary (prev : Option Height) (a b : Height) (ps : List Pair)
    (bound : ∀ p∈prev,val a≤val p) :
    Compatible prev (joinHeight a b) ((across b ps).zip (lefts ps)) := by
  induction ps generalizing prev a b with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨c,d⟩ := p
    change (∀ z∈prev,val (joinHeight a b)≤max (val z) (val (joinHeight b c))) ∧
      val (joinHeight b c)≤max (val (joinHeight a b)) (val (joinHeight c d)) ∧
      Compatible (some (joinHeight b c)) (joinHeight c d) ((across d ps).zip (lefts ps))
    refine ⟨?_,?_,ih (some (joinHeight b c)) c d ?_⟩
    · intro z hz
      have := bound z hz
      simp only [joinVal]; omega
    · simp only [joinVal]; omega
    · intro z hz
      have eq : z=joinHeight b c := (Option.mem_some_iff.mp hz).symm
      rw [eq,joinVal]; omega

private theorem zipParts (ls : List Link) : (ls.map Prod.fst).zip (ls.map Prod.snd)=ls := by
  induction ls with
  | nil => rfl
  | cons h ls ih => exact congrArg (List.cons h) ih

/-- This exact local criterion is also necessary for the alternating
two-view physical middle-owner construction. -/
theorem criterion (x : Height) (ls : List Link) :
    Compatible none x ls ↔ ∃ a b ps, lefts ((a,b)::ps)=x::ls.map Prod.snd ∧ across b ps=ls.map Prod.fst := by
  refine ⟨reconstruct x ls,?_⟩
  rintro ⟨a,b,ps,lh,rh⟩
  have eq := List.cons.inj lh
  have h := necessary none a b ps (by simp)
  rw [rh,show lefts ps=ls.map Prod.snd from eq.2,zipParts,show joinHeight a b=x from eq.1] at h
  exact h

theorem triangle (g : Family) (x : Height) (ls : List Link) (ok : Compatible none x ls)
    (hl : g.leftRecord=architectRecord (true,(x::ls.map Prod.snd).map val))
    (hr : g.rightRecord=architectRecord (true,(ls.map Prod.fst).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨a,b,ps,l,r⟩ := reconstruct x ls ok
  exact W19InterlacedTriangle.triangle g a b ps (by rwa [l]) (by rwa [r]) floor win
end W19NoPeakTriangle
