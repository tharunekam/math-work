/- SPDX-License-Identifier: Apache-2.0
All standing-turn constraints for the arbitrary-length first-host itinerary.
The first left gap will host all the other left gaps. Early C closure permits
the remaining AB-only suffix on both physical owners.
-/
import W19PhysicalRounds
namespace W19FirstHostTurns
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
def acKeys : ℕ → List Key
  | 0 => [(.a,.both)]
  | n+1 => (.a,.second)::(.c,.first)::acKeys n

def bcKeys (m : ℕ) : ℕ → List Key
  | 0 => (.b,.second)::(.c,.both)::(.b,.both)::acKeys m
  | n+1 => (.b,.second)::(.c,.second)::bcKeys m n

def itinerary (n : ℕ) : List Key := (.a,.both)::bcKeys n n

private theorem acRounds (n : ℕ) (x y z : Cursor) (ab ac bc : ℕ)
    (pa : ab%2=0) (pb : ac%2=0) (pc : bc%2=1) (extra : List HeaderReader)
    (hx : remaining x=List.replicate n .second++ .both::extra)
    (hz : remaining z=List.replicate n .first) :
    Ordered ⟨.opened x,.opened y,.opened z,⟨ab,ac,bc⟩⟩ (acKeys n) := by
  induction n generalizing x z ac with
  | zero =>
    apply emitA (r:=.both) (by simp [turn,leftNow,pa,pb]) (by simpa [pending] using hx)
    intro v _
    have ze := exhausted (by simpa using hz)
    subst z
    apply Ordered.finish
    simp [bit,HeaderReader.reads,leftNow,pc]
    omega
  | succ n ih =>
    rw [List.replicate_succ] at hx hz
    apply emitA (x:=.opened x) (r:=.second) (by simp [turn,leftNow,pa,pb]) hx
    intro a ha
    apply emitC (z:=.opened z) (r:=.first) (by simp [turn,leftNow,bit,HeaderReader.reads,pc]; omega) hz
    intro c hc
    apply ih a c (ac+1+1) (by omega) ha hc

private theorem bcRounds (n m : ℕ) (x : Cursor) (y z : State) (bc : ℕ) (pc : bc%2=0)
    (extraA extraB : List HeaderReader)
    (hx : remaining x=List.replicate m .second++ .both::extraA)
    (hy : pending y=List.replicate n .second ++ .second::.both::extraB)
    (hz : pending z=List.replicate n .second ++ .both::List.replicate m .first) :
    Ordered ⟨.opened x,y,z,⟨1,1,bc⟩⟩ (bcKeys m n) := by
  induction n generalizing y z bc with
  | zero =>
    apply emitB (r:=.second) (by simp [turn,leftNow,pc]) (by simpa using hy)
    intro b hb
    apply emitC (r:=.both) (by simp [turn,leftNow,bit,HeaderReader.reads]; omega) (by simpa using hz)
    intro c hc
    apply emitB (y:=.opened b) (r:=.both) (by simp [turn,leftNow,bit,HeaderReader.reads]; omega) hb
    intro b' _
    exact acRounds m x b' c 2 2 (bc+1+1+1) rfl rfl (by omega) extraA hx hc
  | succ n ih =>
    rw [List.replicate_succ] at hy hz
    apply emitB (r:=.second) (by simp [turn,leftNow,pc]) hy
    intro b hb
    apply emitC (r:=.second) (by simp [turn,leftNow,bit,HeaderReader.reads]; omega) hz
    intro c hc
    exact ih (.opened b) (.opened c) (bc+1+1) (by omega) hb hc

theorem ordered (n : ℕ) (x y z : Tree) (extraA extraB : List HeaderReader)
    (hx : leavesOf x=.both::(List.replicate n .second++ .both::extraA))
    (hy : leavesOf y=List.replicate n .second ++ .second::.both::extraB)
    (hz : leavesOf z=List.replicate n .second ++ .both::List.replicate n .first) :
    Ordered (initialWorld x y z) (itinerary n) := by
  apply emitA (x:=.waiting x) (r:=.both) (by exact ⟨rfl,rfl⟩) hx
  intro a ha
  exact bcRounds n n a (.waiting y) (.waiting z) 0 rfl extraA extraB ha hy hz
end W19FirstHostTurns
