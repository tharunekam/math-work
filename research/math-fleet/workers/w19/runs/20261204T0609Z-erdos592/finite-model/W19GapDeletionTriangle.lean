/- SPDX-License-Identifier: Apache-2.0
Deleting an arbitrary single marked leaf from the left tree yields a
right profile with an unconditional fixed-record triangle at every length.
A deletion inside a word merges its two neighboring gaps by maximum.
-/
import W19LeafTape
import W19DeletionTurns
import W19AlignedPhysicalTriangle
namespace W19GapDeletionTriangle
open W19PredictedHeader W19MaskedOwnerTree W19GapTableDecoder W19GapSchedule W19OwnerTraversal
  W19AlignedPhysicalTrees W19LeafTape W19TreeScheduleCertificate W19ExactChoices W19ExactWord

def joinHeight (a b : Height) : Height := if val a≤val b then b else a

theorem joinVal (a b : Height) : val (joinHeight a b)=max (val a) (val b) := by
  unfold joinHeight
  by_cases h : val a≤val b
  · simp [h]
  · simp [h,Nat.max_eq_left (Nat.le_of_not_ge h)]

private def pairTape (p : List Height) (a b : Height) (r : HeaderReader) (s : List Height) : Tape :=
  paint p .both ++ (a,r)::(b,.both)::paint s .both

private def reducedTape (p : List Height) (j : Height) (s : List Height) : Tape :=
  paint p .both ++ (j,.both)::paint s .both

private theorem bothTail (b : Bool) (s : List Height) :
    heard b 0 (paint s .both)=s.map val := by
  simpa [heard] using hearing b s .both rfl []

private theorem pairHears (q : Bool) (p : List Height) (a b : Height) (r : HeaderReader) (s : List Height) :
    heard q 0 (pairTape p a b r s)=
      p.map val++(if r.reads q then val a::val b::s.map val else max (val a) (val b)::s.map val) := by
  rw [pairTape,hearing q p .both rfl]
  cases r <;> cases q <;> simp [heard,HeaderReader.reads,bothTail]

private theorem reducedHears (q : Bool) (p : List Height) (j : Height) (s : List Height) :
    heard q 0 (reducedTape p j s)=p.map val++val j::s.map val := by
  rw [reducedTape,hearing q p .both rfl]
  simp [heard,HeaderReader.reads,bothTail]

/-- Incoming heights include the opening 3. The removed leaf can even be
the very first, in which case the next observed opening remains 3. -/
theorem realize (p : List Height) (a b : Height) (s X Y : List Height)
    (left : p++a::b::s=.three::X) (right : p++joinHeight a b::s=.three::Y) :
    ∃ x y z : Tree, actual false x=(true,X.map val) ∧ actual true x=(true,X.map val) ∧
      actual false y=(true,Y.map val) ∧ actual true y=(true,X.map val) ∧
      actual false z=(true,Y.map val) ∧ actual true z=(true,Y.map val) ∧
      Ordered (initialWorld x y z) (W19DeletionTurns.route s.length p.length) := by
  have lvals : p.map val ++ val a :: val b :: s.map val = 3::X.map val := by
    simpa only [List.map_append,List.map_cons,show val .three=3 from rfl] using congrArg (List.map val) left
  have rvals : p.map val ++ max (val a) (val b) :: s.map val = 3::Y.map val := by
    simpa only [List.map_append,List.map_cons,joinVal,show val .three=3 from rfl] using congrArg (List.map val) right
  have sl (r : HeaderReader) : (pairTape p a b r s).map Prod.fst=.three::X := by
    simpa [pairTape,(stamp p .both).1,(stamp s .both).1] using left
  have sr : (reducedTape p (joinHeight a b) s).map Prod.fst=.three::Y := by
    simpa [reducedTape,(stamp p .both).1,(stamp s .both).1] using right
  obtain ⟨x,lx,px⟩ := W19LeafTape.realize (sl .both)
  obtain ⟨y,ly,py⟩ := W19LeafTape.realize (sl .second)
  obtain ⟨z,lz,pz⟩ := W19LeafTape.realize sr
  refine ⟨x,y,z,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [px,pairHears]; simp [HeaderReader.reads,lvals,profile]
  · rw [px,pairHears]; simp [HeaderReader.reads,lvals,profile]
  · rw [py,pairHears]; simp [HeaderReader.reads,rvals,profile]
  · rw [py,pairHears]; simp [HeaderReader.reads,lvals,profile]
  · rw [pz,reducedHears,joinVal,rvals]; rfl
  · rw [pz,reducedHears,joinVal,rvals]; rfl
  · apply W19DeletionTurns.ordered
    · simpa [pairTape,(stamp p .both).2,(stamp s .both).2,List.replicate_succ] using lx
    · simpa [pairTape,(stamp p .both).2,(stamp s .both).2,List.replicate_succ] using ly
    · simpa [reducedTape,(stamp p .both).2,(stamp s .both).2,List.replicate_succ] using lz

private theorem original (g : Family) (p : List Height) (a b : Height) (s X Y : List Height)
    (l : p++a::b::s=.three::X) (r : p++joinHeight a b::s=.three::Y)
    (hl : g.leftRecord=architectRecord (true,X.map val)) (hr : g.rightRecord=architectRecord (true,Y.map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,aa,ab,ba,bb,ca,cb,order⟩ := realize p a b s X Y l r
  exact W19GapSchedule.triangle g x y z _ _ _ hl hr aa ab ba bb ca cb order floor win

theorem triangle (g : Family) (p : List Height) (a b : Height) (s : List Height)
    (hl : g.leftRecord=architectRecord (true,(p++a::b::s).map val))
    (hr : g.rightRecord=architectRecord (true,(p++joinHeight a b::s).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g :=
  original g (.three::p) a b s _ _ rfl rfl hl hr floor win

theorem deleteFirst (g : Family) (a : Height) (s : List Height)
    (hl : g.leftRecord=architectRecord (true,(a::s).map val)) (hr : g.rightRecord=architectRecord (true,s.map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  apply original g [] .three a s _ _ rfl _ hl hr floor win
  cases a <;> rfl

inductive Deletion : List Height → List Height → Prop
  | first (h : Height) (t : List Height) : Deletion (h::t) t
  | last (p : List Height) (h : Height) : Deletion (p++[h]) p
  | middle (p : List Height) (a b : Height) (s : List Height) :
    Deletion (p++a::b::s) (p++joinHeight a b::s)

theorem anyDeletion (g : Family) {X Y : List Height} (drop : Deletion X Y)
    (hl : g.leftRecord=architectRecord (true,X.map val)) (hr : g.rightRecord=architectRecord (true,Y.map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  cases drop with
  | first h t => exact deleteFirst g h _ hl hr floor win
  | last p h =>
    apply W19AlignedPhysicalTriangle.triangleAligned g (Y.map val) (val h) ?_ ?_ ?_ hr floor win
    · intro n hn
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hn
      cases a <;> decide
    · cases h <;> decide
    · simpa using hl
  | middle p a b s => exact triangle g p a b s hl hr floor win
end W19GapDeletionTriangle
