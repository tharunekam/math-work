/- SPDX-License-Identifier: Apache-2.0
Separate the three physical insertion heights. The first new round
depends only on the masks, not the individual geometric heights.
The old flat seed has its first B-side marks in distinct root children,
so it supports unequal leading gaps and arbitrary common prefixes.
-/
import W19OpeningGraft
import W19ClockWordPhases

namespace W19AsymmetricGraft
open W19PredictedHeader W19MaskedOwnerTree W19PrunedGaps W19GapTableDecoder
  W19GapSchedule W19OwnerTraversal W19TreeScheduleCertificate W19PhysicalRounds
  W19AlignedPhysicalTrees W19UnitPrefixGraft W19SharedHeightGraft W19OpeningGraft

theorem orderedIndependent (ha hb hc : Height) (x y z : Tree) {ks : List Key}
    (hx : x ≠ []) (hy : y ≠ []) (hz : z ≠ [])
    (old : Ordered (initialWorld x y z) ks) :
    Ordered (initialWorld (W19SharedHeightGraft.insert ha x)
      (W19SharedHeightGraft.insert hb y) (W19SharedHeightGraft.insert hc z))
      ((.a,.both)::(.b,.both)::(.c,.both)::ks) := by
  apply round (a:=.waiting _) (b:=.waiting _) (c:=.waiting _) 0 rfl
    (masksNonempty ha hx) (masksNonempty hb hy) (masksNonempty hc hz)
  intro a b c ea eb ec
  exact W19OrderRebase.rebase old 2 rfl a b c ea eb ec

/-- Initial height of the first mark, ignoring the initial carry. -/
def openingPeak : List Signal → Option ℕ
  | [] => none
  | .boundary d :: s => (openingPeak s).map (max d)
  | .leaf false :: s => openingPeak s
  | .leaf true :: _ => some 0

theorem scan_peak (s : List Signal) (d : ℕ) (hit : openingPeak s=some d) :
    ∃ q, ∀ k : ℕ, (scan k s).1=max k d::q := by
  induction s generalizing d with
  | nil => simp [openingPeak] at hit
  | cons x xs ih =>
    cases x with
    | boundary a =>
      cases e : openingPeak xs with
      | none => simp [openingPeak,e] at hit
      | some b =>
        have eq : max a b=d := Option.some.inj (by simpa [openingPeak,e] using hit)
        obtain ⟨q,hq⟩ := ih b e
        refine ⟨q,fun k => ?_⟩
        rw [scan,hq,←eq,Nat.max_assoc]
    | leaf m =>
      cases m with
      | false => exact ih d hit
      | true =>
        have eq : 0=d := Option.some.inj hit
        subst d
        exact ⟨(scan 0 xs).1,fun k => by simp [scan]⟩

theorem projectedPeak (h : Height) (b : Bool) {t : Tree} {X : List ℕ} {d : ℕ}
    (ne : t ≠ []) (hit : openingPeak (openingRest b h t)=some d)
    (old : actual b t=(true,X)) :
    actual b (W19SharedHeightGraft.insert h t)=(true,max (val h) d::X) := by
  obtain ⟨q,hq⟩ := scan_peak _ d hit
  have before : actual b t=(true,q) := by
    rw [actual,oldScan b h ne,hq]
    rfl
  have eq : q=X := congrArg Prod.snd (before.symm.trans old)
  subst X
  rw [actual,newScan b h ne,hq]
  rfl

/-- Once one physical common round has been inserted, arbitrary common
prefixes can precede the two new (not necessarily equal) gap heights. -/
theorem extend (P : List Height) (ha hb hc : Height) (x y z : Tree)
    {L R : List ℕ} {u v : ℕ} {ks : List Key}
    (nx : x ≠ []) (ny : y ≠ []) (nz : z ≠ [])
    (a : actual false (W19SharedHeightGraft.insert ha x)=(true,u::L))
    (b : actual true (W19SharedHeightGraft.insert ha x)=(true,u::L))
    (c : actual false (W19SharedHeightGraft.insert hb y)=(true,v::R))
    (d : actual true (W19SharedHeightGraft.insert hb y)=(true,u::L))
    (e : actual false (W19SharedHeightGraft.insert hc z)=(true,v::R))
    (f : actual true (W19SharedHeightGraft.insert hc z)=(true,v::R))
    (old : Ordered (initialWorld x y z) ks) :
    W19PrefixGraft.Certified (P.map val++u::L) (P.map val++v::R) :=
  W19SharedHeightGraft.certificate P
    (W19SharedHeightGraft.insert ha x) (W19SharedHeightGraft.insert hb y)
    (W19SharedHeightGraft.insert hc z)
    (sharedAfter ha nx) (sharedAfter hb ny) (sharedAfter hc nz)
    a b c d e f (orderedIndependent ha hb hc x y z nx ny nz old)

-- Reuse the original flat seed from W19SharedSeed (private there).
abbrev X : List ℕ := [1,2,3,2,1]
abbrev flatY : List ℕ := [1,1,1,1]

private def flatA : Tree := [⟨⟨.both,[.both]⟩,[⟨.both,[]⟩]⟩,⟨⟨.second,[]⟩,[⟨.second,[.both]⟩,⟨.first,[.first]⟩]⟩]
private def flatB : Tree := [⟨⟨.second,[.second]⟩,[⟨.second,[]⟩]⟩,⟨⟨.second,[]⟩,[⟨.both,[.first,.both,.first,.first]⟩]⟩]
private def flatC : Tree := [⟨⟨.second,[.second,.second,.both,.both,.first,.first,.first]⟩,[]⟩]
private def flatKeys : List Key := [(.a,.both),(.b,.second),(.c,.second),(.b,.second),(.c,.second),(.b,.second),(.c,.second),(.b,.second),(.c,.both),(.b,.both),(.a,.both),(.c,.both),(.b,.first),(.a,.both),(.b,.both),(.c,.first),(.a,.second),(.c,.first),(.a,.second),(.c,.first),(.a,.both)]
private theorem flatOrder : Ordered (initialWorld flatA flatB flatC) flatKeys := by
  apply W19MaskWord.ordered _ _ _ _ [.first,.first] [.first,.first] rfl rfl rfl
  · intro o;cases o <;> decide
  · exact W19ClockWordPhases.turns (p:=⟨false,false,false⟩) rfl rfl rfl
private theorem flatProfiles :
    actual false flatA=(true,X) ∧ actual true flatA=(true,X) ∧
    actual false flatB=(true,flatY) ∧ actual true flatB=(true,X) ∧
    actual false flatC=(true,flatY) ∧ actual true flatC=(true,flatY) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem flatAsymmetric (P : List Height) (h : Height) :
    W19PrefixGraft.Certified (P.map val++val h::X) (P.map val++3::flatY) := by
  cases h with
  | one =>
    exact extend P .one .one .three flatA flatB flatC
      (L:=X) (R:=flatY) (u:=1) (v:=3) (ks:=flatKeys)
      (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl flatOrder
  | two =>
    exact extend P .two .two .three flatA flatB flatC
      (L:=X) (R:=flatY) (u:=2) (v:=3) (ks:=flatKeys)
      (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl flatOrder
  | three =>
    exact extend P .three .three .three flatA flatB flatC
      (L:=X) (R:=flatY) (u:=3) (v:=3) (ks:=flatKeys)
      (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl flatOrder

end W19AsymmetricGraft
