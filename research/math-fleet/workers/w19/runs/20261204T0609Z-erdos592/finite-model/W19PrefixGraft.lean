/- SPDX-License-Identifier: Apache-2.0
Graft the same arbitrary tree of common leaves in front of every owner of
an existing two-profile certificate. Each original positive projection opens
a new top child, so the joining gap is always height three.
-/
import W19OrderRebase
import W19LeafTape
import W19FirstHostTriangle
namespace W19PrefixGraft
open W19PredictedHeader W19MaskedOwnerTree W19PrunedGaps W19GapTableDecoder W19GapSchedule
  W19OwnerTraversal W19AlignedPhysicalTrees W19TreeScheduleCertificate W19PhysicalRounds W19ExactChoices W19ExactWord

def Certified (X Y : List ℕ) : Prop :=
  ∃ (x y z : Tree) (ks : List Key), actual false x=(true,X) ∧ actual true x=(true,X) ∧
    actual false y=(true,Y) ∧ actual true y=(true,X) ∧ actual false z=(true,Y) ∧ actual true z=(true,Y) ∧
    Ordered (initialWorld x y z) ks

def attach (P : List Height) (t : Tree) : Tree := tree (commonTree P) ++ t

private theorem scanAppend (k : ℕ) (s t : List Signal) :
    scan k (s++t)=
      let a := scan k s; let b := scan a.2 t; (a.1++b.1,b.2) := by
  induction s generalizing k with
  | nil => rfl
  | cons e s ih => cases e with
    | boundary => exact ih _
    | leaf b => cases b with
      | false => exact ih _
      | true => simp [scan,ih]

private theorem opens {b : Bool} {t : Tree} {X : List ℕ} (ok : actual b t=(true,X)) :
    (scan 0 (physicalTree b t)).1=3::X := by
  rw [physicalWord,←restoreProfile _ (positive b t)]
  have h := congrArg restore ok
  unfold actual at h
  rw [physicalWord] at h
  exact h

theorem joined (P : List Height) {b : Bool} {t : Tree} {X : List ℕ}
    (ok : actual b t=(true,X)) : actual b (attach P t)=(true,P.map val++3::X) := by
  have eq : physicalTree b (attach P t)=physicalTree b (tree (commonTree P))++physicalTree b t := by
    simp [attach,physicalTree,branch,List.flatMap_append]
  unfold actual
  rw [eq,scanAppend,prefixScan]
  simp only [opens ok,List.cons_append,profile,List.isEmpty_cons,Bool.not_false,List.tail_cons]

private theorem pendingGraft (P : List Height) (t : Tree) :
    leavesOf (attach P t)=List.replicate (P.length+1) .both ++ leavesOf t := by
  have eq : leavesOf (attach P t)=leavesOf (tree (commonTree P))++leavesOf t := by
    simp [attach,leavesOf,List.flatMap_append]
  rw [eq,prefixLeaves]

def prepend (ks : List Key) : ℕ → List Key
  | 0 => ks
  | n+1 => (.a,.both)::(.b,.both)::(.c,.both)::prepend ks n

private theorem continueRounds (x y z : Tree) {ks : List Key} (old : Ordered (initialWorld x y z) ks)
    (n k : ℕ) (even : k%2=0) (a b c : Cursor)
    (ha : remaining a=List.replicate n .both++leavesOf x)
    (hb : remaining b=List.replicate n .both++leavesOf y)
    (hc : remaining c=List.replicate n .both++leavesOf z) :
    Ordered (regular (.opened a) (.opened b) (.opened c) k) (prepend ks n) := by
  induction n generalizing a b c k with
  | zero => exact W19OrderRebase.rebase old k even a b c ha hb hc
  | succ n ih =>
    rw [List.replicate_succ] at ha hb hc
    exact round (a:=.opened a) (b:=.opened b) (c:=.opened c) k even ha hb hc _ (fun a b c ha hb hc =>
      ih (k+2) (by omega) a b c ha hb hc)

theorem graft (P : List Height) {X Y : List ℕ} (cert : Certified X Y) :
    Certified (P.map val++3::X) (P.map val++3::Y) := by
  obtain ⟨x,y,z,ks,aa,ab,ba,bb,ca,cb,old⟩ := cert
  refine ⟨attach P x,attach P y,attach P z,prepend ks (P.length+1),joined P aa,joined P ab,
    joined P ba,joined P bb,joined P ca,joined P cb,?_⟩
  have hh (t : Tree) : pending (.waiting (attach P t))=.both::(List.replicate P.length .both++leavesOf t) := by
    rw [pending,pendingGraft,List.replicate_succ]; rfl
  exact round 0 rfl (hh x) (hh y) (hh z) _ (fun a b c ha hb hc =>
    continueRounds x y z old P.length 2 rfl a b c ha hb hc)

theorem triangle (g : Family) (P : List Height) {X Y : List ℕ} (cert : Certified X Y)
    (hl : g.leftRecord=architectRecord (true,P.map val++3::X))
    (hr : g.rightRecord=architectRecord (true,P.map val++3::Y))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,ks,aa,ab,ba,bb,ca,cb,o⟩ := graft P cert
  exact W19GapSchedule.triangle g x y z _ _ _ hl hr aa ab ba bb ca cb o floor win
end W19PrefixGraft
