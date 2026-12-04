/- SPDX-License-Identifier: Apache-2.0
A shared new physical leaf can be inserted at height h even when the two
old readers first mark different leaves, provided the first old mark of
each lies within the opening component of height h.  The old suffix
chronology is unchanged after prepending one common round.
-/
import W19SharedHeightGraft

namespace W19OpeningGraft
open W19PredictedHeader W19MaskedOwnerTree W19PrunedGaps W19GapTableDecoder
  W19GapSchedule W19OwnerTraversal W19TreeScheduleCertificate W19PhysicalRounds
  W19AlignedPhysicalTrees W19UnitPrefixGraft W19SharedHeightGraft

/-- Every boundary before the first retained leaf is at most h. -/
def OpeningWithin (h : ℕ) : List Signal → Prop
  | [] => False
  | .boundary d :: s => d ≤ h ∧ OpeningWithin h s
  | .leaf false :: s => OpeningWithin h s
  | .leaf true :: _ => True

theorem scan_heads (h : ℕ) (s : List Signal) (a b : ℕ)
    (ha : h ≤ a) (hb : h ≤ b) (within : OpeningWithin h s) :
    ∃ q, (scan a s).1 = a::q ∧ (scan b s).1 = b::q := by
  induction s with
  | nil => exact False.elim within
  | cons x xs ih =>
    cases x with
    | boundary d =>
      obtain ⟨hd, ht⟩ := within
      simpa only [scan, Nat.max_eq_left (hd.trans ha), Nat.max_eq_left (hd.trans hb)] using ih ht
    | leaf m =>
      cases m with
      | false => exact ih within
      | true => exact ⟨(scan 0 xs).1,rfl,rfl⟩

/-- Remove the initial boundaries through the chosen physical level. -/
def openingRest (b : Bool) (h : Height) : Tree → List Signal
  | [] => []
  | ⟨⟨r,rs⟩,bs⟩::gs =>
    match h with
    | .one => .leaf (r.reads b) ::
        (branch 1 (fun v => [.leaf (v.reads b)]) rs ++
         branch 2 (physicalBlock b) bs ++ branch 3 (physicalGroup b) gs)
    | .two => physicalBlock b ⟨r,rs⟩ ++ branch 2 (physicalBlock b) bs ++
        branch 3 (physicalGroup b) gs
    | .three => physicalGroup b ⟨⟨r,rs⟩,bs⟩ ++ branch 3 (physicalGroup b) gs

def Opens (h : Height) (b : Bool) (t : Tree) : Prop :=
  OpeningWithin (val h) (openingRest b h t)

private theorem nonempty {h b t} (within : Opens h b t) : t ≠ [] := by
  intro e
  subst t
  exact within

theorem oldScan (b : Bool) (h : Height) {t : Tree} (ne : t ≠ []) :
    (scan 0 (physicalTree b t)).1 = (scan 3 (openingRest b h t)).1 := by
  cases t with
  | nil => contradiction
  | cons g gs =>
    obtain ⟨⟨r,rs⟩,bs⟩ := g
    cases h <;> simp [openingRest,physicalTree,physicalGroup,physicalBlock,branch,Kids.items,
      scan,List.append_assoc]

theorem newScan (b : Bool) (h : Height) {t : Tree} (ne : t ≠ []) :
    (scan 0 (physicalTree b (insert h t))).1 = 3::(scan (val h) (openingRest b h t)).1 := by
  cases t with
  | nil => contradiction
  | cons g gs =>
    obtain ⟨⟨r,rs⟩,bs⟩ := g
    cases h <;> simp [W19SharedHeightGraft.insert,openingRest,physicalTree,physicalGroup,physicalBlock,branch,Kids.items,
      scan,HeaderReader.reads,val,List.append_assoc]

theorem projectedWithin (h : Height) (b : Bool) {t : Tree} {X : List ℕ}
    (within : Opens h b t) (old : actual b t=(true,X)) :
    actual b (insert h t)=(true,val h::X) := by
  have ne := nonempty within
  have h3 : val h ≤ 3 := by cases h <;> decide
  obtain ⟨q,e₁,e₂⟩ := scan_heads (val h) (openingRest b h t) 3 (val h) h3 (le_refl _) within
  have before : actual b t=(true,q) := by
    rw [actual,oldScan b h ne,e₁]
    rfl
  have eq : q=X := congrArg Prod.snd (before.symm.trans old)
  subst X
  rw [actual,newScan b h ne,e₂]
  rfl

theorem masksNonempty (h : Height) {t : Tree} (ne : t ≠ []) :
    leavesOf (insert h t)=.both::leavesOf t := by
  cases t with
  | nil => contradiction
  | cons g gs =>
    obtain ⟨⟨r,rs⟩,bs⟩ := g
    cases h <;> rfl

theorem sharedAfter (h : Height) {t : Tree} (ne : t ≠ []) :
    SharedFirst (insert h t) := by
  unfold SharedFirst
  rw [masksNonempty h ne]
  rfl

theorem orderedWithin (h : Height) (x y z : Tree) {ks : List Key}
    (hx : x ≠ []) (hy : y ≠ []) (hz : z ≠ [])
    (old : Ordered (initialWorld x y z) ks) :
    Ordered (initialWorld (insert h x) (insert h y) (insert h z))
      ((.a,.both)::(.b,.both)::(.c,.both)::ks) := by
  apply round (a:=.waiting _) (b:=.waiting _) (c:=.waiting _) 0 rfl
    (masksNonempty h hx) (masksNonempty h hy) (masksNonempty h hz)
  intro a b c ha hb hc
  exact W19OrderRebase.rebase old 2 rfl a b c ha hb hc

/-- The opening component, rather than a shared first leaf, is sufficient.
After this first insertion any common prefix can be grafted. -/
theorem certificate (P : List Height) (h : Height) {X Y : List ℕ} (x y z : Tree)
    {ks : List Key}
    (ax : Opens h false x) (bx : Opens h true x)
    (ay : Opens h false y) (byy : Opens h true y)
    (az : Opens h false z) (bz : Opens h true z)
    (a : actual false x=(true,X)) (b : actual true x=(true,X))
    (c : actual false y=(true,Y)) (d : actual true y=(true,X))
    (e : actual false z=(true,Y)) (f : actual true z=(true,Y))
    (old : Ordered (initialWorld x y z) ks) :
    W19PrefixGraft.Certified (P.map val++val h::X) (P.map val++val h::Y) :=
  W19SharedHeightGraft.certificate P (insert h x) (insert h y) (insert h z)
    (sharedAfter h (nonempty ax)) (sharedAfter h (nonempty ay)) (sharedAfter h (nonempty az))
    (projectedWithin h false ax a) (projectedWithin h true bx b)
    (projectedWithin h false ay c) (projectedWithin h true byy d)
    (projectedWithin h false az e) (projectedWithin h true bz f)
    (orderedWithin h x y z (nonempty ax) (nonempty ay) (nonempty az) old)

/-- The new hypothesis is strictly weaker than sharing the first leaf. -/
theorem strictExample : ∃ t : Tree, ¬SharedFirst t ∧ Opens .one false t ∧ Opens .one true t := by
  refine ⟨[⟨⟨.first,[.second]⟩,[]⟩],?_,?_,?_⟩
  · intro h
    have impossible : HeaderReader.first=HeaderReader.both := Option.some.inj h
    cases impossible
  · simp [Opens,openingRest,OpeningWithin,branch,HeaderReader.reads,val]
  · simp [Opens,openingRest,OpeningWithin,branch,HeaderReader.reads,val]

end W19OpeningGraft
