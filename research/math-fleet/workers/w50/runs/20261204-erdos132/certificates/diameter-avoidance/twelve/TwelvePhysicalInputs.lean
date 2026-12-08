import TwelvePaletteReduction
import TwelveCoreContext

namespace Erdos132.TwelvePhysical
open Finset Erdos132.PlanarGram (Plane)
open Erdos132.NineTenReduction (spectrum)
open Erdos132.FieldTables (physicalCore mem_physicalCore MaximumAvoiding)
open Erdos132.DiameterIndependentHalf (Upper)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

private theorem spectrum_positive {A : Finset Plane} {d : ℝ} (hd : d∈spectrum A) : 0<d := by
  obtain ⟨⟨a,b⟩,edge,e⟩ := Finset.mem_image.mp hd
  exact e ▸ dist_pos.mpr (Finset.mem_offDiag.mp edge).2.2


theorem inputs (A : Finset Plane) (size : A.card=12) (few : (rareDistances A).card≤1)
    (limit : (spectrum A).card≤5) :
    ∃ (n : Nat) (x : Nat → Plane) (R : Nat → ℝ), (n=8 ∨ n=9) ∧ Context A n x R ∧
      MaximumAvoiding A (physicalCore n x) (R 4) ∧
      ∀i j : Fin n,i<j → ∃k : Fin 4,dist (x i.val) (x j.val)=R k.val := by
  classical
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1<A.card by omega)
  have non : (spectrum A).Nonempty := ⟨dist u v,Finset.mem_image.mpr
    ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,ne⟩,rfl⟩⟩
  let D := (spectrum A).max' non
  have dA : D∈spectrum A := Finset.max'_mem _ _
  have largest (d : ℝ) (hd : d∈spectrum A) : d≤D := Finset.le_max' _ _ hd
  have positiveD := spectrum_positive dA
  have ceiling : Upper A D := by
    intro p hp q hq
    by_cases same : p=q
    · simpa only [same,dist_self] using positiveD.le
    · exact largest _ (Finset.mem_image.mpr ⟨(p,q),Finset.mem_offDiag.mpr ⟨hp,hq,same⟩,rfl⟩)
  have rare : D∈rareDistances A := Finset.mem_filter.mpr
    ⟨dA,Erdos132.CollinearRare.realized_pos dA,Erdos132.OddDiameterExceptions.diameter_cap ceiling⟩
  rcases Erdos132.TwelveReduction.dichotomy A size dA positiveD ceiling few with h | h
  swap
  · have six := h.1
    change (spectrum A).card=6 at six
    omega
  obtain ⟨five,B,maximum,sizes,_⟩ := h
  have sub := maximum.1
  let palette := (spectrum A).erase D
  have four : palette.card=4 := by
    change ((spectrum A).erase D).card=4
    rw [Finset.card_erase_of_mem dA]
    change (spectrum A).card=5 at five
    omega
  have within (u : Plane) (hu : u∈B) (v : Plane) (hv : v∈B) (ne : u≠v) :
      dist u v∈palette := Finset.mem_erase.mpr ⟨maximum.2.1 u hu v hv ne,Finset.mem_image.mpr
      ⟨(u,v),Finset.mem_offDiag.mpr ⟨sub hu,sub hv,ne⟩,rfl⟩⟩
  let short : Fin 4 ≃ ↥palette := (Finset.equivFinOfCardEq four).symm
  let R (i : Nat) : ℝ := if h : i<4 then (short ⟨i,h⟩).val else D
  let positions : Fin B.card ≃ ↥B := B.equivFin.symm
  let x (i : Nat) : Plane := if h : i<B.card then (positions ⟨i,h⟩).val else 0
  have lookup (i : Fin B.card) : x i.val=(positions i).val := dif_pos i.isLt
  have lookR (i : Fin 4) : R i.val=(short i).val := dif_pos i.isLt
  have last : R 4=D := dif_neg (by decide)
  have ranges (d : ℝ) (hd : d∈palette) : ∃ k : Fin 4, d=R k.val := by
    let k := short.symm ⟨d,hd⟩
    refine ⟨k,?_⟩
    rw [lookR]
    exact (congrArg Subtype.val (short.apply_symm_apply ⟨d,hd⟩)).symm
  have old (k : Fin 4) : R k.val∈(spectrum A).erase D := by
    rw [lookR]
    change (short k).val∈palette
    exact (short k).property
  have core : physicalCore B.card x=B := by
    ext p
    rw [mem_physicalCore]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact (lookup ⟨i,hi⟩).symm ▸ (positions ⟨i,hi⟩).property
    · intro hp
      let i := positions.symm ⟨p,hp⟩
      refine ⟨i.val,i.isLt,?_⟩
      exact (lookup i).trans (congrArg Subtype.val (positions.apply_symm_apply ⟨p,hp⟩))
  have inject (i : Nat) (hi : i<B.card) (j : Nat) (hj : j<B.card) (ne : i≠j) : x i≠x j := by
    intro same
    have e : (positions ⟨i,hi⟩).val=(positions ⟨j,hj⟩).val :=
      (lookup ⟨i,hi⟩).symm.trans (same.trans (lookup ⟨j,hj⟩))
    exact ne (congrArg Fin.val (positions.injective (Subtype.ext e)))
  have maximal := maximum.maximal
  have positive (k : Nat) (hk : k<4) : 0<R k :=
    spectrum_positive (Finset.mem_erase.mp (old ⟨k,hk⟩)).2
  have top (k : Nat) (hk : k<4) : R k<R 4 := by
    obtain ⟨different,mem⟩ := Finset.mem_erase.mp (old ⟨k,hk⟩)
    rw [last]
    exact lt_of_le_of_ne (largest _ mem) different
  have popular (k : Nat) (hk : k<4) : 13≤pairMultiplicity A (R k) := by
    obtain ⟨different,mem⟩ := Finset.mem_erase.mp (old ⟨k,hk⟩)
    by_contra! small
    have h : R k∈rareDistances A := Finset.mem_filter.mpr
      ⟨mem,CollinearRare.realized_pos mem,by omega⟩
    exact different (Finset.card_le_one.mp few (R k) h D rare)
  have all (u : Plane) (hu : u∈A) (v : Plane) (hv : v∈A) (ne : u≠v) :
      ∃ k≤4,dist u v=R k := by
    by_cases e : dist u v=D
    · exact ⟨4,le_rfl,e.trans last.symm⟩
    · have mem : dist u v∈spectrum A := Finset.mem_image.mpr
        ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,ne⟩,rfl⟩
      obtain ⟨k,hit⟩ := ranges _ (Finset.mem_erase.mpr ⟨e,mem⟩)
      exact ⟨k.val,k.isLt.le,hit⟩
  refine ⟨B.card,x,R,sizes,?_,?_,?_⟩
  · refine ⟨size,core.symm ▸ sub,inject,?_,?_,positive,?_,top,all,popular⟩
    · simpa only [core,last] using maximal
    · intro k hk
      rcases lt_or_eq_of_le hk with lt|rfl
      · exact (positive k lt).le
      · exact last.symm ▸ (spectrum_positive dA).le
    · intro i j eq
      rw [lookR,lookR] at eq
      exact short.injective (Subtype.ext eq)
  · simpa only [core,last] using maximum
  · intro i j lt
    apply ranges
    exact within _ ((lookup i).symm ▸ (positions i).property)
      _ ((lookup j).symm ▸ (positions j).property) (inject _ i.isLt _ j.isLt (show i.val≠j.val from lt.ne))

end Erdos132.TwelvePhysical
#print axioms Erdos132.TwelvePhysical.inputs
