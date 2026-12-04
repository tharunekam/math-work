/- SPDX-License-Identifier: Apache-2.0
An arbitrary number of A-both / B-second / C-both / B-first units lets
B strictly alternate its two incident games while A and C align their cuts.
-/
import W19PhysicalRounds
namespace W19AlternatingTurns
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19PhysicalRounds
open W19ClockTraps (Clocks advance bit)
open W19ExactBoard (leftNow)
def mids : ℕ → List HeaderReader
  | 0 => [.second]
  | n+1 => .second::.first::mids n

def route : ℕ → List Key
  | 0 => [(.a,.both),(.b,.second)]
  | n+1 => (.a,.both)::(.b,.second)::(.c,.both)::(.b,.first)::route n

private theorem unit4 {a b c : State} {as bs cs : List HeaderReader} (k : ℕ) (even : k%2=0)
    (ha : pending a=.both::as) (hb : pending b=.second::.first::bs) (hc : pending c=.both::cs)
    (suffix : List Key) (after : ∀ x y z : Cursor, remaining x=as → remaining y=bs → remaining z=cs →
      Ordered (regular (.opened x) (.opened y) (.opened z) (k+2)) suffix) :
    Ordered (regular a b c k) ((.a,.both)::(.b,.second)::(.c,.both)::(.b,.first)::suffix) := by
  obtain ⟨⟨r,cmdA,x⟩,aa,tagA,xx⟩ := takeLeaf ha
  obtain ⟨⟨s,cmdB,y⟩,bb,tagB,yy⟩ := takeLeaf hb
  obtain ⟨⟨t,cmdC,z⟩,cc,tagC,zz⟩ := takeLeaf hc
  obtain ⟨⟨u,cmdD,w⟩,dd,tagD,ww⟩ := takeLeaf (s:=.opened y) yy
  change r=.both at tagA
  change s=.second at tagB
  change t=.both at tagC
  change u=.first at tagD
  subst r s t u
  have odd : (k+1)%2=1 := by omega
  have two : (k+1+1)%2=0 := by omega
  refine Ordered.emit (o:=.a) (m:=⟨.both,cmdA,x⟩) ?_ aa ?_
  · simp [regular,turn,leftNow,even]
  refine Ordered.emit (o:=.b) (m:=⟨.second,cmdB,y⟩) ?_ bb ?_
  · simp [regular,update,advance,bit,HeaderReader.reads,turn,leftNow,odd,even]
  refine Ordered.emit (o:=.c) (m:=⟨.both,cmdC,z⟩) ?_ cc ?_
  · simp [regular,update,advance,bit,HeaderReader.reads,turn,leftNow,odd]
  refine Ordered.emit (o:=.b) (m:=⟨.first,cmdD,w⟩) ?_ dd ?_
  · simp [regular,update,advance,bit,HeaderReader.reads,turn,leftNow,odd,two]
  exact after x w z xx ww zz

private theorem tail (n k : ℕ) (even : k%2=0) (x y z : Cursor)
    (hx : remaining x=List.replicate n .both ++ [.both]) (hy : remaining y=mids n)
    (hz : remaining z=List.replicate n .both) :
    Ordered (regular (.opened x) (.opened y) (.opened z) k) (route n) := by
  induction n generalizing k x y z with
  | zero => exact W19PhysicalRounds.finish k even hx hy hz
  | succ n ih =>
    rw [List.replicate_succ] at hx hz
    exact unit4 (a:=.opened x) (b:=.opened y) (c:=.opened z) k even hx hy hz _ (fun a b c ha hb hc =>
      ih (k+2) (by omega) a b c ha hb hc)

theorem ordered (n : ℕ) (x y z : Tree)
    (hx : leavesOf x=List.replicate (n+1) .both ++ [.both])
    (hy : leavesOf y=mids (n+1)) (hz : leavesOf z=List.replicate (n+1) .both) :
    Ordered (initialWorld x y z) (route (n+1)) := by
  rw [List.replicate_succ] at hx hz
  exact unit4 (a:=.waiting x) (b:=.waiting y) (c:=.waiting z) 0 rfl hx hy hz _ (fun a b c ha hb hc =>
    tail n 2 rfl a b c ha hb hc)
end W19AlternatingTurns
