import IntegralChartLookup
import IntegralSpokeAlternatives
import IntegralEmbeddedSpokes
import IntegralReferencePlanes
import ExtensionAnchors

namespace Erdos132.IntegralPhysicalCandidate

open Finset
open scoped Classical
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.IntegralAnchor (Datum Profile Point Coeff value pin independent)
open Erdos132.IntegralChartLookup (site label)
open Erdos132.IntegralAnchorGeometry (point metric distance_value gap)
open Erdos132.FieldTrilateration (det row distance gramDet)
open Erdos132.PlanarModelTransfer (scaleForm distance_scaleForm)

noncomputable def radius (d : Datum) (β : ℝ) (z : ℝ × ℝ) (i : ℕ) :=
  distance (metric d β) z (site d β i)

noncomputable def old (d : Datum) (β : ℝ) : Finset ℝ := d.lengths.toFinset.image (value β)

theorem old_index {d : Datum} {β y : ℝ} (hy : y∈old d β) :
    ∃ i : Fin d.lengths.length,label d β i=y := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i,h⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hq)
  refine ⟨i,?_⟩
  change value β (d.lengths.getD i.val default)=value β q
  rw [←h]
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem same_area {a b c : Plane} (g : Erdos132.FieldTrilateration.Form ℝ) (A B C : ℝ × ℝ)
    (unitScale : ℝ) (ab : sqDist a b=unitScale*distance g A B) (ac : sqDist a c=unitScale*distance g A C)
    (bc : sqDist b c=unitScale*distance g B C) (physical : Erdos132.ExtensionAnchors.det a b c≠0) :
    det (row g A B) (row g A C)≠0 := by
  apply Erdos132.FieldTrilateration.independent
  intro collapse
  have pos := mul_pos (show (0:ℝ)<4 by norm_num) (sq_pos_of_ne_zero physical)
  have hz : Erdos132.ExtensionAnchors.heron (sqDist a b) (sqDist a c) (sqDist b c)=0 := calc
    _ = unitScale^2*Erdos132.FieldTrilateration.area (distance g A B) (distance g A C) (distance g B C) := by
      rw [ab,ac,bc]
      simp only [Erdos132.ExtensionAnchors.heron,Erdos132.FieldTrilateration.area]
      ring
    _ = 0 := by rw [collapse,mul_zero]
  rw [Erdos132.ExtensionAnchors.heron_eq] at hz
  exact (ne_of_gt pos) hz

/-- Given the chart of the entire Euclidean plane, any site with at most seven
lengths on its old spokes and a distinguished fresh radius used at most once
is one of the explicitly covered coefficient positions. The fresh radius set
and the spoke spectrum use the same unscaled Gram form. -/
theorem covered (d : Datum) {β unitScale : ℝ} (irr : Irrational β)
    (shape : β^2=(d.trace:ℝ)*β+d.constant) (regular : gramDet (metric d β)≠0)
    (p : Fin 9 ↪ Plane) (X : Plane → ℝ × ℝ)
    (pins : ∀ i : Fin 9,X (p i)=site d β i.val)
    (metric_ok : ∀ a b,distance (scaleForm unitScale (metric d β)) (X a) (X b)=sqDist a b)
    (u : Plane) (fresh : Finset ℝ) (special : ℝ) (marked : special∈fresh)
    (sing : ((range 9).filter fun i => radius d β (X u) i=special).card≤1)
    (labels : ∀ i<9,radius d β (X u) i∈old d β ∨ radius d β (X u) i∈fresh)
    (room : fresh.card≤7-d.lengths.length) (frame : d.frame=true) (enumerated : d.enumeration=true) :
    ∃ q : Point,d.coversPoint q=true ∧ point β q=X u := by
  obtain ⟨base,anchors⟩ := Bool.and_eq_true_iff.mp frame
  obtain ⟨edges,circles⟩ := Bool.and_eq_true_iff.mp base
  have palette : d.lengths.length=5 ∨ d.lengths.length=6 := by
    have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edges).1).2
    simpa using valid
  have link (a b : Fin 9) :
      sqDist (p a) (p b) = unitScale*distance (metric d β) (site d β a) (site d β b) := by
    rw [←metric_ok,pins,pins,distance_scaleForm]
  have spoke (a : Fin 9) : sqDist u (p a)=unitScale*radius d β (X u) a.val := by
    rw [←metric_ok,pins,distance_scaleForm]
    rfl
  rcases Erdos132.IntegralSpokeAlternatives.split _ (old d β) fresh special marked sing
    labels _ palette room with circle | many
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
  · obtain ⟨c,mem,ha,hb,hc⟩ := Erdos132.IntegralAnchor.anchors_capture anchors _ many
    obtain ⟨i,hi⟩ := old_index (of_decide_eq_true ha.2)
    obtain ⟨j,hj⟩ := old_index (of_decide_eq_true hb.2)
    obtain ⟨k,hk⟩ := old_index (of_decide_eq_true hc.2)
    exact Erdos132.IntegralChartLookup.at_chart irr shape regular anchors enumerated c mem i j k (X u)
      hi.symm hj.symm hk.symm

private theorem pin_of_mem {d : Datum} (size : d.sites.length=9) {q : Point} (hq : q∈d.sites) :
    ∃ i : Fin 9,pin d i.val=q := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hq
  let i : Fin 9 := ⟨j.val,size ▸ j.isLt⟩
  refine ⟨i,?_⟩
  change d.sites.getD j.val default=q
  rw [←hj]
  simp [List.getD_eq_getElem?_getD,j.isLt]

theorem profile (d : Datum) {β unitScale : ℝ} (irr : Irrational β)
    (shape : β^2=(d.trace:ℝ)*β+d.constant) (regular : gramDet (metric d β)≠0)
    (p : Fin 9 ↪ Plane) (X : Plane → ℝ × ℝ)
    (pins : ∀ i : Fin 9,X (p i)=site d β i.val)
    (metric_ok : ∀ a b,distance (scaleForm unitScale (metric d β)) (X a) (X b)=sqDist a b)
    (u : Plane) (outside : ∀ i : Fin 9,p i≠u)
    (fresh : Finset ℝ) (special : ℝ) (marked : special∈fresh)
    (sing : ((range 9).filter fun i => radius d β (X u) i=special).card≤1)
    (labels : ∀ i<9,radius d β (X u) i∈old d β ∨ radius d β (X u) i∈fresh)
    (room : fresh.card≤7-d.lengths.length) (frame : d.frame=true) (enumerated : d.enumeration=true) :
    ∃ r∈d.profiles,point β r.point=X u := by
  obtain ⟨q,cap,loc⟩ := covered d irr shape regular p X pins metric_ok u fresh special marked sing
    labels room frame enumerated
  have base := (Bool.and_eq_true_iff.mp frame).1
  have edges := (Bool.and_eq_true_iff.mp base).1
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
#print axioms Erdos132.IntegralPhysicalCandidate.old_index
#print axioms Erdos132.IntegralPhysicalCandidate.same_area
#print axioms Erdos132.IntegralPhysicalCandidate.covered
#print axioms Erdos132.IntegralPhysicalCandidate.profile
