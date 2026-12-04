/- SPDX-License-Identifier: Apache-2.0
Static legality of an arbitrary number of common physical rounds, for
all finite owner tree shapes carrying the prescribed chronological masks.
-/
import W19TreeScheduleCertificate
namespace W19PhysicalRounds
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate
open W19ClockTraps (Owner Clocks advance bit)
open W19ExactBoard (leftNow)

def pending : State → List HeaderReader
  | .waiting t => leavesOf t
  | .opened c => remaining c

private theorem firstLeaves (g : Group) (gs : Tree) :
    leavesOf (g::gs)=(first g gs).mask::remaining (first g gs).dest := by
  simp [first,remaining,leavesOf,Kids.items,List.append_assoc]

private theorem nextNone {c : Cursor} (h : next c=none) : c=⟨[],[],[]⟩ := by
  obtain ⟨ls,bs,gs⟩ := c
  cases ls with
  | cons => contradiction
  | nil =>
    cases bs with
    | cons => contradiction
    | nil => cases gs <;> first | rfl | contradiction

theorem exhausted {c : Cursor} (h : remaining c=[]) : c=⟨[],[],[]⟩ := by
  cases e : next c with
  | none => exact nextNone e
  | some m => have hh := (nextLeaves e).symm.trans h; contradiction

theorem takeLeaf {s : State} {r : HeaderReader} {rs} (h : pending s=r::rs) :
    ∃ m, proposal s=some m ∧ m.mask=r ∧ remaining m.dest=rs := by
  cases s with
  | waiting t =>
    cases t with
    | nil => contradiction
    | cons g gs => exact ⟨_,rfl,List.cons.inj ((firstLeaves g gs).symm.trans h)⟩
  | opened c =>
    cases e : next c with
    | none =>
      have eq := nextNone e
      subst c
      contradiction
    | some m => exact ⟨m,e,List.cons.inj ((nextLeaves e).symm.trans h)⟩

def regular (a b c : State) (k : ℕ) : World := ⟨a,b,c,⟨k,k,k⟩⟩

def itinerary : ℕ → List Key
  | 0 => [(.a,.both),(.b,.second)]
  | n+1 => (.a,.both)::(.b,.both)::(.c,.both)::itinerary n

/-- From three equal even clocks, one common mask at all three owners is
legally consumed in A,B,C order. Both incident turns are checked before
every move. All three physical cursors and the remaining itinerary are free. -/
theorem round {a b c : State} {as bs cs : List HeaderReader} (k : ℕ) (even : k%2=0)
    (ha : pending a=.both::as) (hb : pending b=.both::bs) (hc : pending c=.both::cs)
    (tail : List Key)
    (after : ∀ x y z : Cursor, remaining x=as → remaining y=bs → remaining z=cs →
      Ordered (regular (.opened x) (.opened y) (.opened z) (k+2)) tail) :
    Ordered (regular a b c k) ((.a,.both)::(.b,.both)::(.c,.both)::tail) := by
  obtain ⟨⟨r,cmdA,x⟩,aa,tagA,xx⟩ := takeLeaf ha
  obtain ⟨⟨s,cmdB,y⟩,bb,tagB,yy⟩ := takeLeaf hb
  obtain ⟨⟨t,cmdC,z⟩,cc,tagC,zz⟩ := takeLeaf hc
  change r=.both at tagA
  change s=.both at tagB
  change t=.both at tagC
  subst r s t
  have odd : (k+1)%2≠0 := by omega
  refine Ordered.emit (o:=.a) (m:=⟨.both,cmdA,x⟩) ?_ ?_ ?_
  · simp [regular,turn,leftNow,even]
  · exact aa
  refine Ordered.emit (o:=.b) (m:=⟨.both,cmdB,y⟩) ?_ ?_ ?_
  · simp [regular,update,advance,bit,HeaderReader.reads,turn,leftNow,even,odd]
  · exact bb
  refine Ordered.emit (o:=.c) (m:=⟨.both,cmdC,z⟩) ?_ ?_ ?_
  · simp [regular,update,advance,bit,HeaderReader.reads,turn,leftNow,odd]
  · exact cc
  exact after x y z xx yy zz

/-- The final A leaf marks both games; B's final leaf marks only BC.
Already-exhausted C is active in AC and BC after those two legal moves. -/
theorem finish {x y z : Cursor} (k : ℕ) (even : k%2=0)
    (hx : remaining x=[.both]) (hy : remaining y=[.second]) (hz : remaining z=[]) :
    Ordered (regular (.opened x) (.opened y) (.opened z) k) (itinerary 0) := by
  obtain rfl := exhausted hz
  obtain ⟨⟨r,cmdA,x'⟩,aa,tagA,_⟩ := takeLeaf (s:=.opened x) hx
  obtain ⟨⟨s,cmdB,y'⟩,bb,tagB,_⟩ := takeLeaf (s:=.opened y) hy
  change r=.both at tagA
  change s=.second at tagB
  subst r s
  have odd : (k+1)%2≠0 := by omega
  refine Ordered.emit (o:=.a) (m:=⟨.both,cmdA,x'⟩) ?_ ?_ ?_
  · simp [regular,turn,leftNow,even]
  · exact aa
  refine Ordered.emit (o:=.b) (m:=⟨.second,cmdB,y'⟩) ?_ ?_ ?_
  · simp [regular,update,advance,bit,HeaderReader.reads,turn,leftNow,even,odd]
  · exact bb
  apply Ordered.finish
  simp [regular,update,advance,bit,HeaderReader.reads,leftNow,odd]

theorem residual (n k : ℕ) (even : k%2=0) (x y z : Cursor)
    (hx : remaining x=List.replicate n .both ++ [.both])
    (hy : remaining y=List.replicate n .both ++ [.second])
    (hz : remaining z=List.replicate n .both) :
    Ordered (regular (.opened x) (.opened y) (.opened z) k) (itinerary n) := by
  induction n generalizing k x y z with
  | zero => exact finish k even hx hy hz
  | succ n ih =>
    rw [List.replicate_succ] at hx hy hz
    exact round (a:=.opened x) (b:=.opened y) (c:=.opened z) k even hx hy hz (itinerary n) (fun a b c pa pb pc =>
      ih (k+2) (by omega) a b c pa pb pc)

/-- The first common round initializes the three genuine physical owners.
The trees' branching and growth are otherwise arbitrary. -/
theorem ordered (n : ℕ) (x y z : Tree)
    (hx : leavesOf x=List.replicate (n+1) .both ++ [.both])
    (hy : leavesOf y=List.replicate (n+1) .both ++ [.second])
    (hz : leavesOf z=List.replicate (n+1) .both) :
    Ordered (initialWorld x y z) (itinerary (n+1)) := by
  rw [List.replicate_succ] at hx hy hz
  exact round (a:=.waiting x) (b:=.waiting y) (c:=.waiting z) 0 rfl hx hy hz
    (itinerary n) (fun a b c ha hb hc => residual n 2 rfl a b c ha hb hc)

end W19PhysicalRounds
