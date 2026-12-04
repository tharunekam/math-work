/- SPDX-License-Identifier: Apache-2.0
A legal physical mask itinerary can continue from any already-open cursors
with identical pending leaf masks, after a common even shift of all clocks.
-/
import W19PhysicalRounds
namespace W19OrderRebase
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19PhysicalRounds
open W19ClockTraps (Owner Clocks advance bit)
open W19ExactBoard (leftNow)
def shift (k : ℕ) (n : Clocks) : Clocks := ⟨k+n.ab,k+n.ac,k+n.bc⟩

private theorem oldLeaf {st : State} {m : Move} (p : proposal st=some m) :
    pending st=m.mask::remaining m.dest := by
  cases st with
  | opened c => exact nextLeaves p
  | waiting t =>
    cases t with
    | nil => contradiction
    | cons g gs =>
      obtain rfl := Option.some.inj p
      simp [pending,first,remaining,leavesOf,Kids.items,List.append_assoc]

private theorem parity (k n : ℕ) (even : k%2=0) : leftNow (k+n)=leftNow n := by
  simp [leftNow,Nat.add_mod,even]

private theorem shiftAdvance (k : ℕ) (s : Clocks) (o : Owner) (r : HeaderReader) :
    advance (shift k s) ⟨o,r.reads false,r.reads true⟩ =
    shift k (advance s ⟨o,r.reads false,r.reads true⟩) := by
  cases o <;> simp [shift,advance,Nat.add_assoc]

private structure Shadow (k : ℕ) (s t : World) : Prop where
  masks : ∀ o,pending (seat t o)=pending (seat s o)
  opened : ∀ o,∃ c,seat t o=.opened c
  clocks : t.counts=shift k s.counts

private theorem advanceShadow {k s t o} {m : Move} (rel : Shadow k s t)
    (p : proposal (seat s o)=some m) :
    ∃ n : Move, proposal (seat t o)=some n ∧ n.mask=m.mask ∧ Shadow k (update s o m) (update t o n) := by
  obtain ⟨n,ok,tag,ls⟩ := takeLeaf ((rel.masks o).trans (oldLeaf p))
  refine ⟨n,ok,tag,?_,?_,?_⟩
  · intro u
    cases o <;> cases u <;> first | exact ls | exact rel.masks .a | exact rel.masks .b | exact rel.masks .c
  · intro u
    cases o <;> cases u <;> first | exact ⟨_,rfl⟩ | exact rel.opened .a | exact rel.opened .b | exact rel.opened .c
  · cases o <;> simp only [update,rel.clocks,tag,shiftAdvance]

private theorem replay {s ks} (old : Ordered s ks) (k : ℕ) (even : k%2=0) :
    ∀ t, Shadow k s t → Ordered t ks := by
  induction old with
  | @finish x y n ready =>
    rintro ⟨a,b,c,cl⟩ rel
    obtain ⟨x',hx⟩ := rel.opened .a
    obtain ⟨y',hy⟩ := rel.opened .b
    obtain ⟨z',hz⟩ := rel.opened .c
    change a=.opened x' at hx
    change b=.opened y' at hy
    change c=.opened z' at hz
    subst a b c
    have he : remaining z'=[] := rel.masks .c
    obtain rfl := exhausted he
    have hc : cl=shift k n := rel.clocks
    subst cl
    exact Ordered.finish (by simpa only [shift,parity k _ even] using ready)
  | @emit s o m tail ready p _ ih =>
    intro t rel
    obtain ⟨n,np,tag,next⟩ := advanceShadow rel p
    rw [← tag]
    refine Ordered.emit (o:=o) (m:=n) ?_ np (ih _ next)
    rw [rel.clocks]
    cases o <;> simpa only [turn,shift,parity k _ even] using ready

theorem rebase {s ks} (old : Ordered s ks) (k : ℕ) (even : k%2=0) (x y z : Cursor)
    (hx : remaining x=pending s.a) (hy : remaining y=pending s.b) (hz : remaining z=pending s.c) :
    Ordered ⟨.opened x,.opened y,.opened z,shift k s.counts⟩ ks := by
  apply replay old k even
  exact ⟨(fun | .a => hx | .b => hy | .c => hz),(fun | .a => ⟨_,rfl⟩ | .b => ⟨_,rfl⟩ | .c => ⟨_,rfl⟩),rfl⟩
end W19OrderRebase
