/- SPDX-License-Identifier: Apache-2.0
A single second-only B leaf may occur at any point. Equal even clocks permit
the A/B/C round; the unmatched B leaf changes the common parity and equal
odd clocks then permit the C/B/A round, to exhaustion of all three owners.
-/
import W19PhysicalRounds
namespace W19DeletionTurns
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19PhysicalRounds
open W19ClockTraps (Clocks advance bit)
open W19ExactBoard (leftNow)

def backwards : ℕ → List Key
  | 0 => []
  | n+1 => (.c,.both)::(.b,.both)::(.a,.both)::backwards n

def route (n : ℕ) : ℕ → List Key
  | 0 => (.a,.both)::(.b,.second)::backwards (n+1)
  | k+1 => (.a,.both)::(.b,.both)::(.c,.both)::route n k

private theorem reverseRound {a b c : State} {as bs cs : List HeaderReader} (k : ℕ) (odd : k%2=1)
    (ha : pending a=.both::as) (hb : pending b=.both::bs) (hc : pending c=.both::cs) (suffix : List Key)
    (after : ∀ x y z : Cursor, remaining x=as → remaining y=bs → remaining z=cs →
      Ordered (regular (.opened x) (.opened y) (.opened z) (k+2)) suffix) :
    Ordered (regular a b c k) ((.c,.both)::(.b,.both)::(.a,.both)::suffix) := by
  obtain ⟨⟨r,cmdA,x⟩,aa,tagA,xx⟩ := takeLeaf ha
  obtain ⟨⟨s,cmdB,y⟩,bb,tagB,yy⟩ := takeLeaf hb
  obtain ⟨⟨t,cmdC,z⟩,cc,tagC,zz⟩ := takeLeaf hc
  change r=.both at tagA
  change s=.both at tagB
  change t=.both at tagC
  subst r s t
  have even : (k+1)%2=0 := by omega
  refine Ordered.emit (o:=.c) (m:=⟨.both,cmdC,z⟩) ?_ cc ?_
  · simp [regular,turn,leftNow,odd]
  refine Ordered.emit (o:=.b) (m:=⟨.both,cmdB,y⟩) ?_ bb ?_
  · simp [regular,update,advance,bit,HeaderReader.reads,turn,leftNow,odd,even]
  refine Ordered.emit (o:=.a) (m:=⟨.both,cmdA,x⟩) ?_ aa ?_
  · simp [regular,update,advance,bit,HeaderReader.reads,turn,leftNow,even]
  exact after x y z xx yy zz

private theorem tail (n k : ℕ) (odd : k%2=1) (x y z : Cursor)
    (hx : remaining x=List.replicate n .both) (hy : remaining y=List.replicate n .both)
    (hz : remaining z=List.replicate n .both) :
    Ordered (regular (.opened x) (.opened y) (.opened z) k) (backwards n) := by
  induction n generalizing k x y z with
  | zero =>
    obtain rfl := exhausted (by simpa using hz)
    exact Ordered.finish (by simp [leftNow,odd])
  | succ n ih =>
    rw [List.replicate_succ] at hx hy hz
    exact reverseRound (a:=.opened x) (b:=.opened y) (c:=.opened z) k odd hx hy hz _ (fun a b c ha hb hc =>
      ih (k+2) (by omega) a b c ha hb hc)

private theorem bridge (n k : ℕ) (even : k%2=0) (a b c : State)
    (ha : pending a=.both::List.replicate (n+1) .both)
    (hb : pending b=.second::List.replicate (n+1) .both)
    (hc : pending c=List.replicate (n+1) .both) :
    Ordered (regular a b c k) (route n 0) := by
  obtain ⟨⟨r,cmdA,x⟩,aa,tagA,xx⟩ := takeLeaf ha
  obtain ⟨⟨s,cmdB,y⟩,bb,tagB,yy⟩ := takeLeaf hb
  change r=.both at tagA
  change s=.second at tagB
  subst r s
  have odd : (k+1)%2=1 := by omega
  refine Ordered.emit (o:=.a) (m:=⟨.both,cmdA,x⟩) ?_ aa ?_
  · simp [regular,turn,leftNow,even]
  refine Ordered.emit (o:=.b) (m:=⟨.second,cmdB,y⟩) ?_ bb ?_
  · simp [regular,update,advance,bit,HeaderReader.reads,turn,leftNow,even,odd]
  rw [List.replicate_succ] at xx yy hc
  exact reverseRound (a:=.opened x) (b:=.opened y) (c:=c) (k+1) odd xx yy hc _ (fun a b c ha hb hc =>
    tail n (k+1+2) (by omega) a b c ha hb hc)

private theorem front (r n k : ℕ) (even : k%2=0) (a b c : State)
    (ha : pending a=List.replicate r .both ++ .both::List.replicate (n+1) .both)
    (hb : pending b=List.replicate r .both ++ .second::List.replicate (n+1) .both)
    (hc : pending c=List.replicate r .both ++ List.replicate (n+1) .both) :
    Ordered (regular a b c k) (route n r) := by
  induction r generalizing k a b c with
  | zero => exact bridge n k even a b c ha hb hc
  | succ r ih =>
    rw [List.replicate_succ] at ha hb hc
    exact round k even ha hb hc _ (fun a b c ha hb hc =>
      ih (k+2) (by omega) (.opened a) (.opened b) (.opened c) ha hb hc)

theorem ordered (r n : ℕ) (x y z : Tree)
    (hx : leavesOf x=List.replicate r .both ++ .both::List.replicate (n+1) .both)
    (hy : leavesOf y=List.replicate r .both ++ .second::List.replicate (n+1) .both)
    (hz : leavesOf z=List.replicate r .both ++ List.replicate (n+1) .both) :
    Ordered (initialWorld x y z) (route n r) :=
  front r n 0 rfl (.waiting x) (.waiting y) (.waiting z) hx hy hz
end W19DeletionTurns
