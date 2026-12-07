import NineQuartetSorting
import IntegralUnrestrictedGeometry

namespace Erdos132.IntegralAnchor

theorem old_witness {d : Datum} (checked : d.oldOccupied=true) {v : Coeff} (hv : v∈d.lengths) :
    ∃ i j : Fin 9,i<j ∧ distance d (pin d i.val) (pin d j.val)=v := by
  have each := List.all_eq_true.mp checked v hv
  obtain ⟨j,hj,row⟩ := List.any_eq_true.mp each
  obtain ⟨i,hi,eq⟩ := List.any_eq_true.mp row
  have ij := List.mem_range.mp hi
  have j9 := List.mem_range.mp hj
  exact ⟨⟨i,by omega⟩,⟨j,j9⟩,ij,eq_of_beq eq⟩

end Erdos132.IntegralAnchor

namespace Erdos132.NineQuartetCensus

open Finset
open scoped Classical
open Erdos132.IntegralAnchor (Datum Coeff value value_injective pin)
open Erdos132.IntegralAnchorGeometry (point metric distance_value)
open Erdos132.IntegralPhysicalCandidate (radius old free_profile)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.PlanarModelTransfer (scaleForm distance_scaleForm)
open OMA.S_erdos_132 (rareDistances)

theorem all_extensions (d : Table) (c : Datum) (L : List Coeff) (geo : d.geometryChecked c L=true)
    (counts : d.countsChecked=true) (valid : d.checked=true)
    (edges : c.oldEdges=true) (occupied : c.oldOccupied=true) (hist : c.histograms=true)
    (circles : c.circles=true) (free : c.freeAnchors=true) (enumerated : c.enumeration=true)
    {β s : ℝ} (scale : s≠0) (irr : Irrational β) (shape : β^2=(c.trace:ℝ)*β+c.constant)
    (reg : Erdos132.FieldTrilateration.gramDet (metric c β)≠0)
    (f : Fin 13 ↪ Plane) (X : Plane → ℝ × ℝ)
    (pins : ∀ a : Fin 9,X (f (Fin.castAdd 4 a))=point β (pin c a.val))
    (metric_ok : ∀ a b,Erdos132.FieldTrilateration.distance (scaleForm s (metric c β)) (X a) (X b)=sqDist a b)
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(rareDistances (univ.map f)).card := by
  classical
  let sites := univ.map f
  let spectrum := sites.offDiag.image fun a => dist a.1 a.2
  let W := spectrum.image fun r => r^2/s
  let oldSet := old c β
  let fresh := W \ oldSet
  have Wbound : W.card≤7 := (Finset.card_image_le).trans small
  have inW (a b : Fin 13) (ne : a≠b) : sqDist (f a) (f b)/s ∈ W := by
    apply mem_image.mpr
    refine ⟨dist (f a) (f b),?_,rfl⟩
    exact mem_image.mpr ⟨(f a,f b),mem_offDiag.mpr
      ⟨mem_map.mpr ⟨a,mem_univ _,rfl⟩,mem_map.mpr ⟨b,mem_univ _,rfl⟩,f.injective.ne ne⟩,rfl⟩
  have includeOld : oldSet⊆W := by
    intro r hr
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    obtain ⟨a,b,ab,val⟩ := Erdos132.IntegralAnchor.old_witness occupied (List.mem_toFinset.mp hv)
    have inj : Function.Injective (Fin.castAdd 4 : Fin 9 → Fin 13) := fun _ _ h=>Fin.ext (congrArg Fin.val h)
    have present := inW (Fin.castAdd 4 a) (Fin.castAdd 4 b) (inj.ne ab.ne)
    have eq : sqDist (f (Fin.castAdd 4 a)) (f (Fin.castAdd 4 b))/s=value β v := by
      rw [←metric_ok,distance_scaleForm,pins,pins,←distance_value c shape,val]
      field_simp [scale]
    exact eq ▸ present
  have data := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hist).1).1
  have nd : c.lengths.Nodup := of_decide_eq_true (Bool.and_eq_true_iff.mp data).2
  have oldSize : oldSet.card=c.lengths.length := by
    change (c.lengths.toFinset.image (value β)).card=_
    rw [card_image_of_injective _ (value_injective irr),List.toFinset_card_of_nodup nd]
  have partition := card_sdiff_add_card_eq_card includeOld
  have room : fresh.card≤7-c.lengths.length := by
    change fresh.card+oldSet.card=W.card at partition
    omega
  let core : Fin 9 ↪ Plane := ⟨fun a=>f (Fin.castAdd 4 a),fun _ _ h=>Fin.ext (congrArg Fin.val (f.injective h))⟩
  have extra (a : Fin 4) : ∃ r∈c.profiles,X (f (Fin.natAdd 9 a))=point β r.point := by
    let u := f (Fin.natAdd 9 a)
    have sep (b : Fin 9) : core b≠u := by
      intro eq
      have val := congrArg Fin.val (f.injective eq)
      have less := b.isLt
      change b.val=9+a.val at val
      omega
    have labels (i : Nat) (hi : i<9) : radius c β (X u) i∈old c β ∨ radius c β (X u) i∈fresh := by
      by_cases used : radius c β (X u) i∈old c β
      · exact Or.inl used
      · right
        apply mem_sdiff.mpr
        refine ⟨?_,used⟩
        let b : Fin 9 := ⟨i,hi⟩
        have distinct : Fin.natAdd 9 a ≠ Fin.castAdd 4 b := by
          intro eq
          exact sep b (congrArg f eq.symm)
        have base := inW (Fin.natAdd 9 a) (Fin.castAdd 4 b) distinct
        have eq : sqDist u (core b)/s=radius c β (X u) i := by
          rw [←metric_ok,distance_scaleForm,pins]
          change s*radius c β (X u) i/s=radius c β (X u) i
          field_simp [scale]
        exact eq ▸ base
    obtain ⟨r,hr,coord⟩ := free_profile c irr shape reg core X pins metric_ok u sep fresh labels room
      edges circles free enumerated
    exact ⟨r,hr,coord.symm⟩
  exact old_and_four d c L geo counts valid scale irr shape f X pins extra metric_ok small

end Erdos132.NineQuartetCensus
#print axioms Erdos132.NineQuartetCensus.all_extensions
