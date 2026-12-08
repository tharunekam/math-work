import ConicGenericFourSoundness
import ConicPhysicalGenericSpokes
import ConicObserverFamilySoundness
import ConicParameterRootCover

namespace Erdos132.ConicGeneric
open Erdos132.ConicGram (Family)
open Erdos132.ConicFrame (Diagram)
open Erdos132.ConicSpokes (GoodPalette obeys)
open Erdos132.ConicForest (CoversBank badList blocker_nonzero wordKey)
open Erdos132.ConicParameterCover (Packet)
open Erdos132.ConicReduction (Reduction)
open Erdos132.RealRootCover (Coeffs val)

private theorem getD_member {α : Type} (xs : List α) (n : Nat) (d : α) (h : n<xs.length) :
    xs.getD n d∈xs := by
  induction xs generalizing n with
  | nil => simp at h
  | cons a xs ih =>
    cases n with
    | zero => exact .head _
    | succ n => exact .tail _ (ih n (by simpa using h))

/-- The original four distinct added sites in an eleven-point set force a
registered exceptional parameter. No mutual-edge condition or frequency
cap is used to force this specialization. -/
theorem four_force_parameter (F : Family) (C : Diagram) (parts : List Packet) (G : Group)
    (ws : List Reduction) (rows : List Routed) (t anchorZ sixth : ℝ)
    (X Y : Fin 4 → ℝ) (labels : Fin 4 → Nat → Nat)
    (checked : checked C (badList C++parts.map Packet.p) G)
    (routed : dispatch (badList C++parts.map Packet.p) G.sites ws rows=true)
    (every : G.sites.all (entryOK C)=true) (cover : CoversBank F C (rows.map Prod.fst))
    (palette : GoodPalette C t) (positive : 0<sixth) (distinct : ∀ h,h<5 → sixth≠val t (radius C h))
    (bounds : ∀ a i,i<7 → labels a i<6)
    (measured : ∀ a,Measures C (wordKey (labels a)) t sixth (X a) (Y a))
    (anchored : ∀ a,obeys F C t anchorZ (X a) (Y a) (labels a))
    (separate : ∀ a b,X a=X b → Y a=Y b → a=b) :
    ∃ g∈parts,val t g.p=0 := by
  classical
  by_contra none
  have clear (p : Coeffs) (m : p∈badList C++parts.map Packet.p) : val t p≠0 := by
    rcases List.mem_append.mp m with old|special
    · obtain ⟨j,hj,eq⟩:=List.getElem_of_mem old
      have same : (badList C).getD j []=p := by simpa [List.getD,hj] using eq
      rw [←same]
      exact blocker_nonzero C t palette j hj
    · obtain ⟨g,member,rfl⟩:=List.mem_map.mp special
      exact fun root=>none ⟨g,member,root⟩
  have free : ∀ j,j<(badList C++parts.map Packet.p).length →
      val t ((badList C++parts.map Packet.p).getD j [])≠0 :=
    fun j hj=>clear _ (getD_member _ j [] hj)
  apply four_physical_impossible C G _ t sixth X Y checked every free positive distinct separate
  intro a
  obtain ⟨b,hb,key,root⟩:=cover t anchorZ (X a) (Y a) (labels a) palette (bounds a) (anchored a)
  obtain ⟨e,he,matchWord⟩:=bank_to_chart t _ G.sites ws rows b routed hb free root
  exact ⟨e,he,by rw [matchWord,key]; exact measured a⟩

end Erdos132.ConicGeneric
#print axioms Erdos132.ConicGeneric.four_force_parameter
