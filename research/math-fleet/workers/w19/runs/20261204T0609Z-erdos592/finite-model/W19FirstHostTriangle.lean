/- SPDX-License-Identifier: Apache-2.0
A first-gap-maximal left profile allows every right profile of the required
length in a genuine fixed-record triangle. The physical nesting is the S(0)
template documented in NESTING.md, now proved for the actual root game.
-/
import W19LeafTape
import W19FirstHostTurns
import W19AlignedPhysicalTriangle
namespace W19FirstHostTriangle
open W19PredictedHeader W19MaskedOwnerTree W19GapTableDecoder W19GapSchedule W19OwnerTraversal
  W19AlignedPhysicalTrees W19LeafTape W19TreeScheduleCertificate W19ExactChoices W19ExactWord

private def hinge (pre : List Height) (last : Height) (post : List Height) : Tape :=
  paint pre .second ++ (last,.both)::paint post .first

private theorem hingeData (pre : List Height) (j : Height) (post : List Height) :
    (hinge pre j post).map Prod.fst=pre++j::post ∧
    (hinge pre j post).map Prod.snd=List.replicate pre.length .second ++ .both::List.replicate post.length .first := by
  simp [hinge,(stamp pre .second).1,(stamp pre .second).2,(stamp post .first).1,(stamp post .first).2]

private theorem firstHears (pre : List Height) (j : Height) (post : List Height) (k : ℕ) :
    heard false k (hinge pre j post)=max (peak k pre) (val j)::post.map val := by
  rw [hinge,silent false k pre .second rfl]
  simp only [heard,HeaderReader.reads,if_true]
  simpa only [List.append_nil,heard] using congrArg (List.cons (max (peak k pre) (val j)))
    (hearing false post .first rfl [])

private theorem secondHears (pre : List Height) (j : Height) (post : List Height) :
    heard true 0 (hinge pre j post)=pre.map val++[val j] := by
  rw [hinge,hearing true pre .second rfl]
  simp only [heard,HeaderReader.reads,if_true,Nat.zero_max]
  have no := silent true 0 post .first rfl []
  simpa only [List.append_nil,heard] using congrArg (fun x => pre.map val ++ val j :: x) no

private theorem splitLast (h : Height) (ts : List Height) :
    ∃ pre j,pre++[j]=h::ts := by
  induction ts using List.reverseRecOn with
  | nil => exact ⟨[],h,rfl⟩
  | append_singleton ls v _ => exact ⟨h::ls,v,rfl⟩

private theorem maximum {pre tail : List Height} {h j : Height}
    (eq : pre++[j]=h::tail) (bound : ∀ a∈tail,val a≤val h) :
    max (peak 0 pre) (val j)=val h := by
  calc max (peak 0 pre) (val j) = peak 0 (pre++[j]) := by simp [peak,List.foldl_append]
       _ = peak (val h) tail := by rw [eq]; simp [peak]
       _ = val h := peakBound bound

private theorem starts (r : HeaderReader) (pre post : List Height) (j : Height) :
    ((.three,r)::hinge pre j post).map Prod.fst=.three::(pre++j::post) :=
  congrArg (List.cons _) (hingeData pre j post).1

theorem realize (h : Height) (tail Y : List Height) (size : Y.length=tail.length)
    (big : ∀ a∈tail,val a≤val h) :
    ∃ x y z : Tree,
      actual false x=(true,(h::tail).map val) ∧ actual true x=(true,(h::tail).map val) ∧
      actual false y=(true,Y.map val) ∧ actual true y=(true,(h::tail).map val) ∧
      actual false z=(true,Y.map val) ∧ actual true z=(true,Y.map val) ∧
      Ordered (initialWorld x y z) (W19FirstHostTurns.itinerary tail.length) := by
  obtain ⟨pre,j,eq⟩ := splitLast h tail
  obtain ⟨cs,v,cEq⟩ := splitLast .three Y
  have np : pre.length=tail.length := by simpa using congrArg List.length eq
  have nc : cs.length=Y.length := by simpa using congrArg List.length cEq
  have vals : pre.map val++[val j]=val h::tail.map val := by simpa using congrArg (List.map val) eq
  have cv : cs.map val++[val v]=3::Y.map val := by simpa [val] using congrArg (List.map val) cEq
  have cstart : (hinge cs v Y).map Prod.fst=.three::(Y++Y) := by
    rw [(hingeData cs v Y).1]
    simpa [List.append_assoc] using congrArg (fun l => l++Y) cEq
  obtain ⟨x,lx,px⟩ := W19LeafTape.realize (starts .both pre tail j)
  obtain ⟨y,ly,py⟩ := W19LeafTape.realize (starts .second pre Y j)
  obtain ⟨z,lz,pz⟩ := W19LeafTape.realize cstart
  have tri : val .three = 3 := rfl
  have tj : val j≤3 := by cases j <;> decide
  have endC : max (peak 0 cs) (val v)=3 := maximum cEq (fun a _ => by cases a <;> decide)
  refine ⟨x,y,z,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [px]; simp [heard,tri,HeaderReader.reads,firstHears,maximum eq big,profile]
  · rw [px]; simp [heard,tri,HeaderReader.reads,secondHears,vals,profile]
  · rw [py]; simp [heard,tri,HeaderReader.reads,firstHears,threeBound,Nat.max_eq_left tj,profile]
  · rw [py]; simp [heard,tri,HeaderReader.reads,secondHears,vals,profile]
  · rw [pz,firstHears,endC]; rfl
  · rw [pz,secondHears,cv]; rfl
  · apply W19FirstHostTurns.ordered tail.length x y z (List.replicate tail.length .first) (List.replicate Y.length .first)
    · simpa [(hingeData pre j tail).2,np] using lx
    · rw [ly,List.map_cons,(hingeData pre j Y).2,np]
      have slide : HeaderReader.second :: List.replicate tail.length .second =
          List.replicate tail.length .second ++ [.second] :=
        (List.replicate_succ ..).symm.trans (List.replicate_succ' ..)
      simpa only [List.cons_append,List.append_assoc,List.nil_append] using
        congrArg (fun ls => ls++ .both::List.replicate Y.length HeaderReader.first) slide
    · simpa [(hingeData cs v Y).2,nc,size] using lz

theorem triangle (g : Family) (h : Height) (tail Y : List Height) (size : Y.length=tail.length)
    (big : ∀ a∈tail,val a≤val h) (hl : g.leftRecord=architectRecord (true,(h::tail).map val))
    (hr : g.rightRecord=architectRecord (true,Y.map val)) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,a,b,c,d,e,f,order⟩ := realize h tail Y size big
  exact W19GapSchedule.triangle g x y z _ _ _ hl hr a b c d e f order floor win
end W19FirstHostTriangle
