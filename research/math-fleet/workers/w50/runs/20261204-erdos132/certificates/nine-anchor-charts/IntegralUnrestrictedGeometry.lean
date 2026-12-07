import IntegralSpokeAlternatives
import IntegralPhysicalCandidate

namespace Erdos132.IntegralAnchor

def Datum.freeAnchors (d : Datum) : Bool :=
  (d.charts.all fun c => checkColumns d c) &&
  (List.range 512).all fun m =>
    ((List.range 9).countP m.testBit < 9-2*(7-d.lengths.length)) ||
    d.charts.any (fun c => containsPins m c.pins)

theorem anchors_of_free {d : Datum} (h : d.freeAnchors=true) : d.anchors=true := by
  obtain ⟨first,rows⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨first,List.all_eq_true.mpr ?_⟩
  intro m hm
  rcases Bool.or_eq_true.mp (List.all_eq_true.mp rows m hm) with small | found
  · apply Bool.or_eq_true.mpr
    left
    have less := of_decide_eq_true small
    exact decide_eq_true (by omega)
  · exact Bool.or_eq_true.mpr (.inr found)

theorem free_anchors_capture {d : Datum} (checked : d.freeAnchors=true) (f : Nat → Bool)
    (large : 9-2*(7-d.lengths.length)≤(List.range 9).countP f) :
    ∃ c∈d.charts,(c.pins.1<9 ∧ f c.pins.1=true) ∧
      (c.pins.2.1<9 ∧ f c.pins.2.1=true) ∧ (c.pins.2.2<9 ∧ f c.pins.2.2=true) := by
  let m := supportMask 9 f
  have bound : m<512 := mask_bound 9 f
  have count : (List.range 9).countP m.testBit=(List.range 9).countP f := by
    apply List.countP_congr
    intro i hi
    have small := List.mem_range.mp hi
    simp [m,read_mask,small]
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 m (List.mem_range.mpr bound)
  rw [Bool.or_eq_true] at row
  have choose := row.resolve_left (fun lo => by
    have lt := of_decide_eq_true lo
    omega)
  obtain ⟨c,mem,bits⟩ := List.any_eq_true.mp choose
  have hit (i : Nat) (h : m.testBit i=true) : i<9 ∧ f i=true := by
    simpa [m,read_mask] using h
  obtain ⟨ab,cc⟩ := Bool.and_eq_true_iff.mp bits
  obtain ⟨aa,bb⟩ := Bool.and_eq_true_iff.mp ab
  exact ⟨c,mem,hit _ aa,hit _ bb,hit _ cc⟩

end Erdos132.IntegralAnchor

namespace Erdos132.IntegralSpokeAlternatives

open Finset
open scoped Classical

theorem free_split {α : Type*} [DecidableEq α] (radius : ℕ → α) (old fresh : Finset α)
    (labels : ∀ i<9,radius i∈old ∨ radius i∈fresh)
    (k : ℕ) (room : fresh.card≤7-k) :
    (∃ i j h : ℕ,i<j ∧ j<h ∧ h<9 ∧ radius i=radius j ∧ radius i=radius h) ∨
    9-2*(7-k)≤(List.range 9).countP (fun i => decide (radius i∈old)) := by
  classical
  let S := Finset.range 9
  let E := S.filter fun i => radius i∈old
  let F := S \ E
  let fiber := fun t : α => S.filter fun i => radius i=t
  by_cases many : ∃ t∈fresh,2<(fiber t).card
  · obtain ⟨t,_ht,many⟩ := many
    obtain ⟨i,hi,j,hj,h,hh,ij,jh⟩ := increasing many
    obtain ⟨_,ri⟩ := mem_filter.mp hi
    obtain ⟨_,rj⟩ := mem_filter.mp hj
    obtain ⟨ph,rh⟩ := mem_filter.mp hh
    exact Or.inl ⟨i,j,h,ij,jh,mem_range.mp ph,ri.trans rj.symm,ri.trans rh.symm⟩
  · right
    have outside (i : ℕ) (hi : i∈F) : radius i∈fresh := by
      obtain ⟨hin,hout⟩ := mem_sdiff.mp hi
      exact (labels i (mem_range.mp hin)).resolve_left (fun e => hout (mem_filter.mpr ⟨hin,e⟩))
    have each : ∀ t∈fresh,(F.filter (fun i => radius i=t)).card≤2 := by
      intro t ht
      have sub : F.filter (fun i => radius i=t)⊆fiber t := by
        intro i hi
        have h := mem_filter.mp hi
        exact mem_filter.mpr ⟨(mem_sdiff.mp h.1).1,h.2⟩
      exact (card_le_card sub).trans (Nat.le_of_not_gt (fun large => many ⟨t,ht,large⟩))
    have room_left : F.card≤fresh.card*2 := calc
      _ = ∑ t∈fresh,(F.filter fun i => radius i=t).card := card_eq_sum_card_fiberwise outside
      _ ≤ ∑ _t∈fresh,2 := sum_le_sum each
      _ = _ := by simp
    have partition := card_sdiff_add_card_eq_card (show E⊆S from filter_subset _ _)
    rw [count_filter]
    have oldCard : ((range 9).filter (fun i => decide (radius i∈old)=true)).card=E.card := by
      simp [E,S]
    rw [oldCard]
    change F.card+E.card=9 at partition
    omega

end Erdos132.IntegralSpokeAlternatives

namespace Erdos132.IntegralPhysicalCandidate

open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.IntegralAnchor (Datum Profile Point Coeff value pin independent)
open Erdos132.IntegralChartLookup (site label)
open Erdos132.IntegralAnchorGeometry (point metric distance_value gap)
open Erdos132.FieldTrilateration (det row distance gramDet)
open Erdos132.PlanarModelTransfer (scaleForm distance_scaleForm)

theorem freely_covered (d : Datum) {β unitScale : ℝ} (irr : Irrational β)
    (shape : β^2=(d.trace:ℝ)*β+d.constant) (regular : gramDet (metric d β)≠0)
    (p : Fin 9 ↪ Plane) (X : Plane → ℝ × ℝ)
    (pins : ∀ i : Fin 9,X (p i)=site d β i.val)
    (metric_ok : ∀ a b,distance (scaleForm unitScale (metric d β)) (X a) (X b)=sqDist a b)
    (u : Plane) (fresh : Finset ℝ)
    (labels : ∀ i<9,radius d β (X u) i∈old d β ∨ radius d β (X u) i∈fresh)
    (room : fresh.card≤7-d.lengths.length) (circles : d.circles=true) (free : d.freeAnchors=true) (enumerated : d.enumeration=true) :
    ∃ q : Point,d.coversPoint q=true ∧ point β q=X u := by
  have anchors := Erdos132.IntegralAnchor.anchors_of_free free
  have link (a b : Fin 9) :
      sqDist (p a) (p b) = unitScale*distance (metric d β) (site d β a) (site d β b) := by
    rw [←metric_ok,pins,pins,distance_scaleForm]
  have spoke (a : Fin 9) : sqDist u (p a)=unitScale*radius d β (X u) a.val := by
    rw [←metric_ok,pins,distance_scaleForm]
    rfl
  rcases Erdos132.IntegralSpokeAlternatives.free_split _ (old d β) fresh labels _ room with circle | many
  · obtain ⟨i,j,k,ij,jk,hk,same₁,same₂⟩ := circle
    let a : Fin 9 := ⟨i,by omega⟩
    let b : Fin 9 := ⟨j,by omega⟩
    let c : Fin 9 := ⟨k,hk⟩
    have ij' : a≠b := fun h => (Nat.ne_of_lt ij) (congrArg Fin.val h)
    have jk' : b≠c := fun h => (Nat.ne_of_lt jk) (congrArg Fin.val h)
    have ik' : a≠c := fun h => (Nat.ne_of_lt (Nat.lt_trans ij jk)) (congrArg Fin.val h)
    have equal₁ : sqDist u (p a)=sqDist u (p b) := by rw [spoke,spoke]; exact congrArg (unitScale*·) same₁
    have equal₂ : sqDist u (p a)=sqDist u (p c) := by rw [spoke,spoke]; exact congrArg (unitScale*·) same₂
    have physical := Erdos132.ExtensionAnchors.equal_radii u (p a) (p b) (p c)
      (p.injective.ne ij') (p.injective.ne ik') (p.injective.ne jk') equal₁ equal₂
    have rows := same_area _ (site d β i) (site d β j) (site d β k) unitScale (link a b) (link a c) (link b c) physical
    have noZero := rows
    rw [Erdos132.FieldTrilateration.row_det] at noZero
    have coord := right_ne_zero_of_mul noZero
    apply Erdos132.IntegralChartLookup.at_center shape circles enumerated (i,j,k)
      (Erdos132.IntegralAnchor.increasing_triple ij jk hk)
      ((Erdos132.IntegralChartLookup.independent_iff d irr shape (i,j,k)).mpr coord) (X u) rows
    · exact sub_eq_zero.mpr same₁
    · exact sub_eq_zero.mpr same₂
  · obtain ⟨c,mem,ha,hb,hc⟩ := Erdos132.IntegralAnchor.free_anchors_capture free _ many
    obtain ⟨i,hi⟩ := old_index (of_decide_eq_true ha.2)
    obtain ⟨j,hj⟩ := old_index (of_decide_eq_true hb.2)
    obtain ⟨k,hk⟩ := old_index (of_decide_eq_true hc.2)
    exact Erdos132.IntegralChartLookup.at_chart irr shape regular anchors enumerated c mem i j k (X u)
      hi.symm hj.symm hk.symm

theorem free_profile (d : Datum) {β unitScale : ℝ} (irr : Irrational β)
    (shape : β^2=(d.trace:ℝ)*β+d.constant) (regular : gramDet (metric d β)≠0)
    (p : Fin 9 ↪ Plane) (X : Plane → ℝ × ℝ)
    (pins : ∀ i : Fin 9,X (p i)=site d β i.val)
    (metric_ok : ∀ a b,distance (scaleForm unitScale (metric d β)) (X a) (X b)=sqDist a b)
    (u : Plane) (outside : ∀ i : Fin 9,p i≠u)
    (fresh : Finset ℝ)
    (labels : ∀ i<9,radius d β (X u) i∈old d β ∨ radius d β (X u) i∈fresh)
    (room : fresh.card≤7-d.lengths.length) (edges : d.oldEdges=true) (circles : d.circles=true) (free : d.freeAnchors=true) (enumerated : d.enumeration=true) :
    ∃ r∈d.profiles,point β r.point=X u := by
  obtain ⟨q,cap,loc⟩ := freely_covered d irr shape regular p X pins metric_ok u fresh
    labels room circles free enumerated
  have size : d.sites.length=9 := eq_of_beq
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edges).1).1
  have notOld : q∉d.sites := by
    intro mem
    obtain ⟨i,hi⟩ := pin_of_mem size mem
    have equal : X (p i)=X u := (pins i).trans ((congrArg (point β) hi).trans loc)
    have positive := Erdos132.PlanarGram.sqDist_pos (outside i)
    rw [←metric_ok,equal] at positive
    simpa [Erdos132.FieldTrilateration.distance,Erdos132.FieldTrilateration.norm,
      Erdos132.FieldTrilateration.difference] using positive
  let enc : Coeff ↪ ℝ := ⟨value β,Erdos132.IntegralAnchor.value_injective irr⟩
  have row (a : Point) (ha : a∈d.sites) : enc (Erdos132.IntegralAnchor.distance d q a) ∈
      d.lengths.toFinset.map enc ∨ enc (Erdos132.IntegralAnchor.distance d q a)∈fresh := by
    obtain ⟨i,hi⟩ := pin_of_mem size ha
    have same : enc (Erdos132.IntegralAnchor.distance d q a)=radius d β (X u) i.val := by
      change value β (Erdos132.IntegralAnchor.distance d q a)=_
      rw [distance_value d shape,loc,←hi]
      rfl
    rw [same]
    simpa only [old,Finset.map_eq_image,enc,Function.Embedding.coeFn_mk] using labels i.val i.isLt
  obtain ⟨r,mem,h⟩ := Erdos132.IntegralAnchor.profile_of_embedded_spokes enc cap notOld fresh room row
  exact ⟨r,mem,(congrArg (point β) h).trans loc⟩

end Erdos132.IntegralPhysicalCandidate
#print axioms Erdos132.IntegralAnchor.free_anchors_capture
#print axioms Erdos132.IntegralSpokeAlternatives.free_split
#print axioms Erdos132.IntegralPhysicalCandidate.freely_covered
#print axioms Erdos132.IntegralPhysicalCandidate.free_profile
