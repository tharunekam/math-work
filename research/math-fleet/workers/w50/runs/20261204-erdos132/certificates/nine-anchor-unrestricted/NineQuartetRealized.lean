import NineQuartetPhysical
import IntegralReferencePlanes
import IntegralAnchorFrequencies

namespace Erdos132.NineQuartetCensus

open Finset
open scoped Classical
open Erdos132.IntegralAnchor (Datum Coeff value value_injective)
open Erdos132.IntegralAnchorGeometry (point metric distance_value)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.PlanarModelTransfer (scaleForm distance_scaleForm)
open OMA.S_erdos_132 (rareDistances)

theorem slot_increasing {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) :
    StrictMono (slot i j k l) := by
  intro a b ab
  have small₁ := a.isLt
  have small₂ := b.isLt
  have order : a.val<b.val := ab
  unfold slot
  split_ifs <;> omega

theorem slot_bound {n i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (last : l<n)
    (a : Fin 13) : slot i j k l a<9+n := by
  unfold slot
  split_ifs <;> omega

theorem active_pair (d : Table) (i j k l : Nat) {v : Nat} (mem : v∈d.activeLabels i j k l) :
    ∃ a b : Fin 13,a<b ∧ d.pair (slot i j k l a) (slot i j k l b)=v := by
  have h := List.mem_toFinset.mp mem
  change v∈d.edgeList i j k l at h
  rw [d.map_slots] at h
  obtain ⟨⟨a,b⟩,hab,eq⟩ := List.mem_map.mp h
  have inList := List.mem_toFinset.mpr hab
  rw [physicalPairs_set] at inList
  exact ⟨a,b,(mem_filter.mp inList).2,eq⟩

/-- A real plane realization of the thirteen integral positions automatically
supplies the injective length labels, their canonical counts and the
three-distance conclusion. The input bound counts actual Euclidean lengths. -/
theorem geometric_three (d : Table) (c : Datum) (L : List Coeff)
    (geo : d.geometryChecked c L=true) (counts : d.countsChecked=true) (valid : d.checked=true)
    {i j k l : Nat} (ij : i<j) (jk : j<k) (kl : k<l) (last : l<d.newSites)
    {β s : ℝ} (regular : s≠0) (irr : Irrational β) (shape : β^2=(c.trace:ℝ)*β+c.constant)
    (f : Fin 13 ↪ Plane) (X : Plane → ℝ × ℝ)
    (coordinate : ∀ a : Fin 13,X (f a)=point β ((allSites c).getD (slot i j k l a) default))
    (metric_ok : ∀ a b,Erdos132.FieldTrilateration.distance (scaleForm s (metric c β)) (X a) (X b)=sqDist a b)
    (small : (((univ.map f).offDiag).image fun e => dist e.1 e.2).card≤7) :
    3≤(rareDistances (univ.map f)).card := by
  classical
  let col := fun a b : Fin 13 => d.pair (slot i j k l a) (slot i j k l b)
  let length := fun v => Real.sqrt (s*value β (L.getD v default))
  have code (a b : Fin 13) (ab : a<b) :
      L[col a b]?=some (Erdos132.IntegralAnchor.distance c
        ((allSites c).getD (slot i j k l a) default) ((allSites c).getD (slot i j k l b) default)) :=
    d.pair_value geo (slot_increasing ij jk kl ab) (slot_bound ij jk kl last b)
  have square (a b : Fin 13) (ab : a<b) : sqDist (f a) (f b)=s*value β (L.getD (col a b) default) := by
    have exactValue : L.getD (col a b) default=Erdos132.IntegralAnchor.distance c
        ((allSites c).getD (slot i j k l a) default) ((allSites c).getD (slot i j k l b) default) := by
      rw [List.getD_eq_getElem?_getD,code a b ab]
      rfl
    rw [exactValue,←metric_ok,distance_scaleForm,coordinate,coordinate,distance_value c shape]
  have edge (a b : Fin 13) (ab : a<b) : dist (f a) (f b)=length (col a b) := by
    change dist (f a) (f b)=Real.sqrt (s*value β (L.getD (col a b) default))
    rw [←square a b ab,sqDist,Real.sqrt_sq (dist_nonneg : 0≤dist (f a) (f b))]
  have present (v : Nat) (hv : v∈d.activeLabels i j k l) :
      L[v]?=some (L.getD v default) ∧ (length v)^2=s*value β (L.getD v default) := by
    obtain ⟨a,b,ab,equal⟩ := active_pair d i j k l hv
    change col a b=v at equal
    subst v
    constructor
    · rw [List.getD_eq_getElem?_getD,code a b ab]
      rfl
    · rw [←edge a b ab]
      exact square a b ab
  have tail := (Bool.and_eq_true_iff.mp geo).1
  have nodup : L.Nodup := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tail).1).2
  have faithful : Set.InjOn length (d.activeLabels i j k l : Set Nat) := by
    intro a ha b hb equal
    obtain ⟨av,aa⟩ := present a ha
    obtain ⟨bv,bb⟩ := present b hb
    have relation := aa.symm.trans ((congrArg (fun t : ℝ => t^2) equal).trans bb)
    have same := (value_injective irr) (mul_left_cancel₀ regular relation)
    rw [←same] at bv
    exact Erdos132.IntegralAnchor.unique_slot L nodup av bv
  have finite : (d.activeLabels i j k l).image length ⊆
      ((univ.map f).offDiag.image fun e => dist e.1 e.2) := by
    intro r hr
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hr
    obtain ⟨a,b,lt,eq⟩ := active_pair d i j k l hv
    exact mem_image.mpr ⟨(f a,f b),mem_offDiag.mpr
      ⟨mem_map.mpr ⟨_,mem_univ _,rfl⟩,mem_map.mpr ⟨_,mem_univ _,rfl⟩,f.injective.ne lt.ne⟩,
      (edge a b lt).trans (congrArg length eq)⟩
  have enough := card_le_card finite
  rw [card_image_of_injOn faithful] at enough
  exact physical_three d geo counts valid ij jk kl last (enough.trans small) f length faithful edge

end Erdos132.NineQuartetCensus
#print axioms Erdos132.NineQuartetCensus.geometric_three
