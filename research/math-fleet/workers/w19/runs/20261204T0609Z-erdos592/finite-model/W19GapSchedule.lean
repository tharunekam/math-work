/- SPDX-License-Identifier: Apache-2.0
An arbitrary static schedule with the two assigned adjacent height-three
gap profiles yields an accepted fixed-record word. The scheduler does
not need to provide Architect records or prove their equality.
-/
import W19GapTableDecoder
import W19TreeScheduleCertificate
namespace W19GapSchedule
open W19PhysicalRecordTable W19MaskedOwnerTree W19PrunedGaps W19GapTableDecoder
  W19TreeScheduleCertificate W19ExactWord W19ExactChoices

abbrev Signature := Bool × List ℕ

def actual (b : Bool) (t : Tree) : Signature := profile (scan 0 (physicalTree b t)).1

def architectRecord (p : Signature) := digits (decode (restore p))

theorem recovers (b : Bool) (t : Tree) : decode (restore (actual b t))=table b t := by
  rw [actual,physicalWord,restoreProfile _ (positive _ _),decodeWord _ (positive _ _)]

theorem recordOf {b : Bool} {t : Tree} {p : Signature} (h : actual b t=p) :
    digits (table b t)=architectRecord p := by
  subst p
  exact congrArg digits (recovers b t).symm

/-- If both sides have empty adjacent-gap lists, the retained-leaf bit
still distinguishes a zero-quota root from the unique one-leaf table. -/
theorem empty_singleton :
    architectRecord (false,[])=[0] ∧ architectRecord (true,[])=[1,0,0] := by decide

/-- All six hypotheses involve physical maximum crossing heights only,
together with existence of a first projected leaf. There are no bounds
on the numbers of leaves and no equal-record or instruction-check inputs. -/
theorem acceptsGaps (x y z : Tree) (L R : Signature) (keys : List Key)
    (aL : actual false x=L) (aR : actual true x=L)
    (bL : actual false y=R) (bR : actual true y=L)
    (cL : actual false z=R) (cR : actual true z=R)
    (order : Ordered (initialWorld x y z) keys) :
    ∃ es, es.map key=keys ∧ accepts (architectRecord L) (architectRecord R) es=true :=
  acceptsSchedule x y z _ _ keys (recordOf aL) (recordOf aR) (recordOf bL)
    (recordOf bR) (recordOf cL) (recordOf cR) order

/-- A fixed-record root win on the two uniquely decoded profiles yields
the actual common triangle for any clock-legal physical schedule. -/
theorem triangle (g : Family) (x y z : Tree) (L R : Signature) (keys : List Key)
    (left : g.leftRecord=architectRecord L) (right : g.rightRecord=architectRecord R)
    (aL : actual false x=L) (aR : actual true x=L)
    (bL : actual false y=R) (bR : actual true y=L)
    (cL : actual false z=R) (cR : actual true z=R)
    (order : Ordered (initialWorld x y z) keys) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨es,_,ok⟩ := acceptsGaps x y z L R keys aL aR bL bR cL cR order
  exact certificate g es (by rwa [left,right]) floor win

end W19GapSchedule
