/- SPDX-License-Identifier: Apache-2.0 -/
import W19UnitPrefixGraft
namespace W19SharedHeightGraft
open W19PredictedHeader W19MaskedOwnerTree W19PrunedGaps W19GapTableDecoder W19GapSchedule
  W19OwnerTraversal W19TreeScheduleCertificate W19PhysicalRounds W19AlignedPhysicalTrees
  W19UnitPrefixGraft

/-- A common new physical leaf followed by the prescribed crossing into the old tree. -/
def insert (h : Height) : Tree → Tree
  | [] => []
  | ⟨⟨r,rs⟩,bs⟩::gs =>
    match h with
    | .one => ⟨⟨.both,r::rs⟩,bs⟩::gs
    | .two => ⟨⟨.both,[]⟩,⟨r,rs⟩::bs⟩::gs
    | .three => ⟨⟨.both,[]⟩,[]⟩::⟨⟨r,rs⟩,bs⟩::gs

theorem masks (h : Height) {t : Tree} (both : SharedFirst t) :
    leavesOf (insert h t)=.both::leavesOf t := by
  cases t with
  | nil => contradiction
  | cons g gs =>
    obtain ⟨⟨r,rs⟩,bs⟩ := g
    cases h <;> rfl

theorem projected (h : Height) (b : Bool) {t : Tree} {X : List ℕ} (both : SharedFirst t)
    (old : actual b t=(true,X)) : actual b (insert h t)=(true,val h::X) := by
  cases t with
  | nil => contradiction
  | cons g gs =>
    obtain ⟨⟨r,rs⟩,bs⟩ := g
    have tag : r=HeaderReader.both := Option.some.inj both
    subst r
    cases h <;> simp [insert,actual,physicalTree,physicalGroup,physicalBlock,branch,Kids.items,
      scan,profile,HeaderReader.reads,val] at old ⊢ <;> exact old

def attach (P : List Height) (t : Tree) : Tree := P.foldr insert t

private theorem shared (P : List Height) {t : Tree} (both : SharedFirst t) : SharedFirst (attach P t) := by
  induction P with
  | nil => exact both
  | cons h p ih =>
    unfold SharedFirst
    rw [show attach (h::p) t=insert h (attach p t) from rfl,masks h ih]
    rfl

theorem projectedAll (P : List Height) (b : Bool) {t : Tree} {X : List ℕ} (both : SharedFirst t)
    (old : actual b t=(true,X)) : actual b (attach P t)=(true,P.map val++X) := by
  induction P with
  | nil => exact old
  | cons h p ih => exact projected h b (shared p both) ih

theorem orderedAll (P : List Height) (x y z : Tree) {ks : List Key}
    (hx : SharedFirst x) (hy : SharedFirst y) (hz : SharedFirst z)
    (old : Ordered (initialWorld x y z) ks) :
    Ordered (initialWorld (attach P x) (attach P y) (attach P z)) (W19PrefixGraft.prepend ks P.length) := by
  induction P with
  | nil => exact old
  | cons h p ih =>
    apply round (a:=.waiting _) (b:=.waiting _) (c:=.waiting _) 0 rfl
      (masks h (shared p hx)) (masks h (shared p hy)) (masks h (shared p hz))
    intro a b c ha hb hc
    exact W19OrderRebase.rebase ih 2 rfl a b c ha hb hc

theorem certificate (P : List Height) {X Y : List ℕ} (x y z : Tree) {ks : List Key}
    (hx : SharedFirst x) (hy : SharedFirst y) (hz : SharedFirst z)
    (a : actual false x=(true,X)) (b : actual true x=(true,X)) (c : actual false y=(true,Y))
    (d : actual true y=(true,X)) (e : actual false z=(true,Y)) (f : actual true z=(true,Y))
    (old : Ordered (initialWorld x y z) ks) :
    W19PrefixGraft.Certified (P.map val++X) (P.map val++Y) :=
  ⟨attach P x,attach P y,attach P z,W19PrefixGraft.prepend ks P.length,projectedAll P false hx a,
    projectedAll P true hx b,projectedAll P false hy c,projectedAll P true hy d,
    projectedAll P false hz e,projectedAll P true hz f,orderedAll P x y z hx hy hz old⟩
end W19SharedHeightGraft
