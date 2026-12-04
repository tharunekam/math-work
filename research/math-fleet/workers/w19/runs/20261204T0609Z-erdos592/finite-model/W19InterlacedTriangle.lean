/- SPDX-License-Identifier: Apache-2.0
If the gaps in the two prescribed records are the successive pairwise maxima
of a single interleaved middle-owner word, all three physical roots realize
their original payoffs at unbounded length.
-/
import W19GapDeletionTriangle
import W19AlternatingTurns
namespace W19InterlacedTriangle
open W19PredictedHeader W19MaskedOwnerTree W19GapTableDecoder W19GapSchedule W19OwnerTraversal
  W19AlignedPhysicalTrees W19LeafTape W19TreeScheduleCertificate W19ExactChoices W19ExactWord
  W19GapDeletionTriangle
abbrev Pair := Height × Height

def lefts (ps : List Pair) : List Height := ps.map (fun p => joinHeight p.1 p.2)
def across (prev : Height) : List Pair → List Height
  | [] => []
  | (a,b)::ps => joinHeight prev a :: across b ps

private def tape : List Pair → Tape
  | [] => []
  | (a,b)::ps => (a,.first)::(b,.second)::tape ps

private theorem lhs (ps : List Pair) :
    heard true 0 (tape ps)=(lefts ps).map val := by
  induction ps with
  | nil => rfl
  | cons p ps ih => obtain ⟨a,b⟩ := p; simpa [tape,heard,lefts,HeaderReader.reads,joinVal] using congrArg (List.cons (max (val a) (val b))) ih

private theorem rhs (k : Height) (ps : List Pair) :
    heard false (val k) (tape ps)=(across k ps).map val := by
  induction ps generalizing k with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    simpa [tape,heard,across,HeaderReader.reads,joinVal] using congrArg (List.cons (max (val k) (val a))) (ih b)

private theorem middleMasks (ps : List Pair) :
    HeaderReader.second :: (tape ps).map Prod.snd=W19AlternatingTurns.mids ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih => obtain ⟨a,b⟩ := p; exact congrArg (fun ys => .second::.first::ys) ih

private theorem own (is : List Height) :
    ∃ t : Tree, leavesOf t=List.replicate (is.length+1) .both ∧
      ∀ b, actual b t=(true,is.map val) := by
  obtain ⟨t,ls,h⟩ := W19LeafTape.realize ((stamp (.three::is) .both).1)
  refine ⟨t,ls.trans (stamp (.three::is) .both).2,?_⟩
  intro b
  rw [h]
  have all := hearing b (.three::is) .both rfl []
  simp only [List.append_nil,heard] at all
  rw [all]
  rfl

private theorem acrossLength (h : Height) (p : List Pair) : (across h p).length=p.length := by
  induction p generalizing h with
  | nil => rfl
  | cons p ps ih => obtain ⟨a,b⟩ := p; exact congrArg Nat.succ (ih b)

theorem realize (a b : Height) (ps : List Pair) :
    let X := (lefts ((a,b)::ps)).map val
    let Y := (across b ps).map val
    ∃ x y z : Tree, actual false x=(true,X) ∧ actual true x=(true,X) ∧ actual false y=(true,Y) ∧
      actual true y=(true,X) ∧ actual false z=(true,Y) ∧ actual true z=(true,Y) ∧
      Ordered (initialWorld x y z) (W19AlternatingTurns.route (ps.length+1)) := by
  dsimp only
  obtain ⟨x,lx,px⟩ := own (lefts ((a,b)::ps))
  obtain ⟨z,lz,pz⟩ := own (across b ps)
  let mid : Tape := (.three,.second)::tape ((a,b)::ps)
  have st : mid.map Prod.fst=.three::(tape ((a,b)::ps)).map Prod.fst := rfl
  obtain ⟨y,ly,py⟩ := W19LeafTape.realize st
  refine ⟨x,y,z,px false,px true,?_,?_,pz false,pz true,?_⟩
  · rw [py]
    have bound : val a≤3 := by cases a <;> decide
    change profile (max (val .three) (val a) :: heard false (max 0 (val b)) (tape ps))=_
    simp only [show val .three=3 from rfl,Nat.max_eq_left bound,Nat.zero_max,rhs]
    rfl
  · rw [py]
    change profile (3 :: heard true 0 (tape ((a,b)::ps)))=_
    rw [lhs]
    rfl
  · apply W19AlternatingTurns.ordered
    · rw [lx]
      simp only [lefts,List.length_map,List.length_cons,List.replicate_succ']
    · exact ly.trans (middleMasks _)
    · simpa only [acrossLength] using lz

theorem triangle (g : Family) (a b : Height) (ps : List Pair)
    (hl : g.leftRecord=architectRecord (true,(lefts ((a,b)::ps)).map val))
    (hr : g.rightRecord=architectRecord (true,(across b ps).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,aa,ab,ba,bb,ca,cb,o⟩ := realize a b ps
  exact W19GapSchedule.triangle g x y z _ _ _ hl hr aa ab ba bb ca cb o floor win
end W19InterlacedTriangle
