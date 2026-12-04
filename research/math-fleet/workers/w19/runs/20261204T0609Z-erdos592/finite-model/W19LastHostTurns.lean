/- SPDX-License-Identifier: Apache-2.0
Schedule all heights of the final-gap-hosting U(m-1) construction on the
actual three physical owners. Both incident turns are checked throughout.
-/
import W19PhysicalRounds
namespace W19LastHostTurns
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19PhysicalRounds
open W19ClockTraps (Clocks advance bit)
open W19ExactBoard (leftNow)
private abbrev incA (ab ac bc : ℕ) (r : HeaderReader) : Clocks :=
  ⟨ab+bit (r.reads false),ac+bit (r.reads true),bc⟩
private abbrev incB (ab ac bc : ℕ) (r : HeaderReader) : Clocks :=
  ⟨ab+bit (r.reads false),ac,bc+bit (r.reads true)⟩
private abbrev incC (ab ac bc : ℕ) (r : HeaderReader) : Clocks :=
  ⟨ab,ac+bit (r.reads false),bc+bit (r.reads true)⟩

private theorem emitA {x y z : State} {ab ac bc : ℕ} {r : HeaderReader} {rs : List HeaderReader} {w : List Key}
    (ready : turn ⟨ab,ac,bc⟩ .a) (h : pending x=r::rs)
    (cont : ∀ v, remaining v=rs → Ordered ⟨(.opened v),y,z,incA ab ac bc r⟩ w) :
    Ordered ⟨x,y,z,⟨ab,ac,bc⟩⟩ ((.a,r)::w) := by
  obtain ⟨⟨r',cmd,v⟩,ok,eq,tail⟩ := takeLeaf h
  change r'=r at eq
  subst r'
  exact Ordered.emit (o:=.a) (m:=⟨r,cmd,v⟩) ready ok (cont v tail)

private theorem emitB {x y z : State} {ab ac bc : ℕ} {r : HeaderReader} {rs : List HeaderReader} {w : List Key}
    (ready : turn ⟨ab,ac,bc⟩ .b) (h : pending y=r::rs)
    (cont : ∀ v, remaining v=rs → Ordered ⟨x,(.opened v),z,incB ab ac bc r⟩ w) :
    Ordered ⟨x,y,z,⟨ab,ac,bc⟩⟩ ((.b,r)::w) := by
  obtain ⟨⟨r',cmd,v⟩,ok,eq,tail⟩ := takeLeaf h
  change r'=r at eq
  subst r'
  exact Ordered.emit (o:=.b) (m:=⟨r,cmd,v⟩) ready ok (cont v tail)

private theorem emitC {x y z : State} {ab ac bc : ℕ} {r : HeaderReader} {rs : List HeaderReader} {w : List Key}
    (ready : turn ⟨ab,ac,bc⟩ .c) (h : pending z=r::rs)
    (cont : ∀ v, remaining v=rs → Ordered ⟨x,y,(.opened v),incC ab ac bc r⟩ w) :
    Ordered ⟨x,y,z,⟨ab,ac,bc⟩⟩ ((.c,r)::w) := by
  obtain ⟨⟨r',cmd,v⟩,ok,eq,tail⟩ := takeLeaf h
  change r'=r at eq
  subst r'
  exact Ordered.emit (o:=.c) (m:=⟨r,cmd,v⟩) ready ok (cont v tail)
def finalKeys : ℕ → List Key
  | 0 => [(.b,.second)]
  | n+1 => (.b,.second)::(.c,.second)::finalKeys n

def midKeys (m : ℕ) : ℕ → List Key
  | 0 => (.c,.both)::(.a,.both)::finalKeys m
  | n+1 => (.c,.first)::(.a,.second)::midKeys m n

def startKeys (m : ℕ) : ℕ → List Key
  | 0 => (.a,.both)::(.b,.both)::midKeys m m
  | n+1 => (.a,.first)::(.b,.first)::startKeys m n

private theorem finalRounds (n : ℕ) (x y z : Cursor) (ab ac bc : ℕ)
    (ha : ab%2=1) (hb : ac%2=1) (hc : bc%2=0)
    (by' : remaining y=List.replicate n .second++[.second]) (cz : remaining z=List.replicate n .second) :
    Ordered ⟨.opened x,.opened y,.opened z,⟨ab,ac,bc⟩⟩ (finalKeys n) := by
  induction n generalizing y z bc with
  | zero =>
    apply emitB (y:=.opened y) (r:=.second) (by simp [turn,leftNow,ha,hc]) (by simpa [pending] using by')
    intro y' _
    obtain rfl := exhausted (by simpa using cz)
    apply Ordered.finish
    simp [bit,HeaderReader.reads,leftNow,hb]; omega
  | succ n ih =>
    rw [List.replicate_succ] at by' cz
    apply emitB (y:=.opened y) (r:=.second) (by simp [turn,leftNow,ha,hc]) by'
    intro y' hy
    apply emitC (z:=.opened z) (r:=.second) (by simp [turn,leftNow,bit,HeaderReader.reads,hb]; omega) cz
    intro z' hz
    exact ih y' z' (bc+1+1) (by omega) hy hz

private theorem middle (n m : ℕ) (x y : Cursor) (z : State) (ab ac : ℕ)
    (even : ab%2=0) (odd : ac%2=1)
    (ax : remaining x=List.replicate n .second++[.both])
    (by' : remaining y=List.replicate m .second++[.second])
    (cz : pending z=List.replicate n .first++ .both::List.replicate m .second) :
    Ordered ⟨.opened x,.opened y,z,⟨ab,ac,1⟩⟩ (midKeys m n) := by
  induction n generalizing x z ac with
  | zero =>
    apply emitC (r:=.both) (by simp [turn,leftNow,odd]) (by simpa using cz)
    intro z' hz
    apply emitA (x:=.opened x) (r:=.both) (by simp [turn,leftNow,bit,HeaderReader.reads,even]; omega) (by simpa [pending] using ax)
    intro x' _
    exact finalRounds m x' y z' (ab+1) (ac+1+1) 2 (by omega) (by omega) rfl by' hz
  | succ n ih =>
    rw [List.replicate_succ] at ax cz
    apply emitC (r:=.first) (by simp [turn,leftNow,odd]) cz
    intro z' hz
    apply emitA (x:=.opened x) (r:=.second) (by simp [turn,leftNow,bit,HeaderReader.reads,even]; omega) ax
    intro x' hx
    exact ih x' (.opened z') (ac+1+1) (by omega) hx hz

private theorem early (n m : ℕ) (x y z : State) (ab : ℕ) (even : ab%2=0)
    (ax : pending x=List.replicate n .first++ .both::(List.replicate m .second++[.both]))
    (by' : pending y=List.replicate n .first++ .both::(List.replicate m .second++[.second]))
    (cz : pending z=List.replicate m .first++ .both::List.replicate m .second) :
    Ordered ⟨x,y,z,⟨ab,0,0⟩⟩ (startKeys m n) := by
  induction n generalizing x y ab with
  | zero =>
    apply emitA (r:=.both) (by simp [turn,leftNow,even]) (by simpa using ax)
    intro x' hx
    apply emitB (r:=.both) (by simp [turn,leftNow,bit,HeaderReader.reads];omega) (by simpa using by')
    intro y' hy
    exact middle m m x' y' z (ab+1+1) 1 (by omega) rfl hx hy cz
  | succ n ih =>
    rw [List.replicate_succ] at ax by'
    apply emitA (r:=.first) (by simp [turn,leftNow,even]) ax
    intro x' hx
    apply emitB (r:=.first) (by simp [turn,leftNow,bit,HeaderReader.reads]; omega) by'
    intro y' hy
    exact ih (.opened x') (.opened y') (ab+1+1) (by omega) hx hy

theorem ordered (n : ℕ) (x y z : Tree)
    (hx : leavesOf x=List.replicate n .first++ .both::(List.replicate n .second++[.both]))
    (hy : leavesOf y=List.replicate n .first++ .both::(List.replicate n .second++[.second]))
    (hz : leavesOf z=List.replicate n .first++ .both::List.replicate n .second) :
    Ordered (initialWorld x y z) (startKeys n n) :=
  early n n (.waiting x) (.waiting y) (.waiting z) 0 rfl hx hy hz
end W19LastHostTurns
