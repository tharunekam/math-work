/- SPDX-License-Identifier: Apache-2.0
A physical tree whose first leaf is seen by both lanes can duplicate that
leaf inside its first block. On all three owners together this prepends a
legal common round, with one new unit gap in both input profiles.
-/
import W19PrefixGraft
import W19CertifiedCover
namespace W19UnitPrefixGraft
open W19PredictedHeader W19MaskedOwnerTree W19PrunedGaps W19GapTableDecoder W19GapSchedule
  W19OwnerTraversal W19TreeScheduleCertificate W19PhysicalRounds

def SharedFirst (t : Tree) : Prop := (leavesOf t).head?=some .both

def duplicate : Tree → Tree
  | [] => []
  | ⟨⟨r,rs⟩,bs⟩::gs => ⟨⟨r,r::rs⟩,bs⟩::gs

theorem duplicateMasks {t : Tree} (both : SharedFirst t) : leavesOf (duplicate t)=.both::leavesOf t := by
  cases t with
  | nil => contradiction
  | cons g gs =>
    obtain ⟨⟨r,rs⟩,bs⟩ := g
    have tag : r=HeaderReader.both := Option.some.inj both
    subst r
    rfl

theorem duplicateProfile (b : Bool) {t : Tree} {X : List ℕ} (both : SharedFirst t)
    (old : actual b t=(true,X)) : actual b (duplicate t)=(true,1::X) := by
  cases t with
  | nil => contradiction
  | cons g gs =>
    obtain ⟨⟨r,rs⟩,bs⟩ := g
    have tag : r=HeaderReader.both := Option.some.inj both
    subst r
    simp [duplicate,actual,physicalTree,physicalGroup,physicalBlock,branch,Kids.items,
      scan,profile,HeaderReader.reads] at old ⊢
    exact old

/-- Two positive lanes need not share their first physical leaf. Duplicating
a first-lane-only leaf adds no gap in the second lane. -/
theorem firstOnlyExample : ∃ t : Tree, ¬SharedFirst t ∧ actual false t=(true,[1]) ∧
    actual true t=(true,[]) ∧ actual false (duplicate t)=(true,[1,1]) ∧
    actual true (duplicate t)=(true,[]) := by
  refine ⟨[⟨⟨.first,[.both]⟩,[]⟩],?_,rfl,rfl,rfl,rfl⟩
  intro h
  have impossible : HeaderReader.first=HeaderReader.both := Option.some.inj h
  cases impossible

private theorem duplicateShared {t : Tree} (both : SharedFirst t) : SharedFirst (duplicate t) := by
  unfold SharedFirst
  rw [duplicateMasks both]
  rfl

theorem duplicateOrder (x y z : Tree) {ks : List Key}
    (hx : SharedFirst x) (hy : SharedFirst y) (hz : SharedFirst z) (old : Ordered (initialWorld x y z) ks) :
    Ordered (initialWorld (duplicate x) (duplicate y) (duplicate z))
      ((.a,.both)::(.b,.both)::(.c,.both)::ks) := by
  apply round (a:=.waiting (duplicate x)) (b:=.waiting (duplicate y)) (c:=.waiting (duplicate z))
    0 rfl (duplicateMasks hx) (duplicateMasks hy) (duplicateMasks hz)
  intro a b c ha hb hc
  exact W19OrderRebase.rebase old 2 rfl a b c ha hb hc

def grow : ℕ → Tree → Tree
  | 0,t => t
  | n+1,t => duplicate (grow n t)

private theorem grownShared (n : ℕ) {t : Tree} (h : SharedFirst t) : SharedFirst (grow n t) := by
  induction n with
  | zero => exact h
  | succ n ih => exact duplicateShared ih

theorem profileAfter (n : ℕ) (b : Bool) {t : Tree} {X : List ℕ} (shared : SharedFirst t)
    (old : actual b t=(true,X)) : actual b (grow n t)=(true,List.replicate n 1++X) := by
  induction n with
  | zero => exact old
  | succ n ih => simpa only [grow,List.replicate_succ,List.cons_append] using
      duplicateProfile b (grownShared n shared) ih

theorem orderedAfter (n : ℕ) (x y z : Tree) {ks : List Key}
    (hx : SharedFirst x) (hy : SharedFirst y) (hz : SharedFirst z) (old : Ordered (initialWorld x y z) ks) :
    Ordered (initialWorld (grow n x) (grow n y) (grow n z)) (W19PrefixGraft.prepend ks n) := by
  induction n with
  | zero => exact old
  | succ n ih => exact duplicateOrder _ _ _ (grownShared n hx) (grownShared n hy) (grownShared n hz) ih

theorem graft (n : ℕ) {X Y : List ℕ} (x y z : Tree) {ks : List Key}
    (hx : SharedFirst x) (hy : SharedFirst y) (hz : SharedFirst z)
    (a : actual false x=(true,X)) (b : actual true x=(true,X)) (c : actual false y=(true,Y))
    (d : actual true y=(true,X)) (e : actual false z=(true,Y)) (f : actual true z=(true,Y))
    (old : Ordered (initialWorld x y z) ks) :
    W19PrefixGraft.Certified (List.replicate n 1++X) (List.replicate n 1++Y) :=
  ⟨grow n x,grow n y,grow n z,W19PrefixGraft.prepend ks n,profileAfter n false hx a,
    profileAfter n true hx b,profileAfter n false hy c,profileAfter n true hy d,
    profileAfter n false hz e,profileAfter n true hz f,orderedAfter n x y z hx hy hz old⟩

theorem entry (n : ℕ) {X Y : List ℕ} (x y z : Tree) {ks : List Key}
    (hx : SharedFirst x) (hy : SharedFirst y) (hz : SharedFirst z)
    (a : actual false x=(true,X)) (b : actual true x=(true,X)) (c : actual false y=(true,Y))
    (d : actual true y=(true,X)) (e : actual false z=(true,Y)) (f : actual true z=(true,Y))
    (old : Ordered (initialWorld x y z) ks) :
    ∃ out : W19CertifiedCover.Entry,W19CertifiedCover.Checks out=true ∧
      out.leftRecord=architectRecord (true,List.replicate n 1++X) ∧
      out.rightRecord=architectRecord (true,List.replicate n 1++Y) := by
  obtain ⟨xx,yy,zz,keys,aa,ab,ba,bb,ca,cb,o⟩ := graft n x y z hx hy hz a b c d e f old
  obtain ⟨es,_,ok⟩ := acceptsGaps xx yy zz _ _ keys aa ab ba bb ca cb o
  exact ⟨⟨_,_,es⟩,ok,rfl,rfl⟩
end W19UnitPrefixGraft
