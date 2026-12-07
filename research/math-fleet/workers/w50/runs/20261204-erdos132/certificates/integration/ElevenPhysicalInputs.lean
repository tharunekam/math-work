import ElevenMaximalRoot
import FieldRootExcluded
import FieldMaximumCore

namespace Erdos132.ElevenMaximalRoot
open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.NineTenReduction (spectrum spectrum_mono)
open Erdos132.FieldTables (physicalCore mem_physicalCore avoids MaximalAvoiding MaximumAvoiding maximum_avoiding ElevenCoreContext)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

private theorem spectrum_positive {A : Finset Plane} {d : ℝ} (hd : d∈spectrum A) : 0<d := by
  obtain ⟨⟨a,b⟩,edge,e⟩ := Finset.mem_image.mp hd
  exact e ▸ dist_pos.mpr (Finset.mem_offDiag.mp edge).2.2

/-- Select the actual maximal diameter-free core and enumerate its four global
short lengths. The proof constructs the positive, injective original palette,
its multiplicity lower bounds and an enumeration of every physical core site. -/
theorem physical_inputs (A : Finset Plane) (size : A.card=11) (few : (rareDistances A).card≤1) :
    ∃ (n : Nat) (x : Nat → Plane) (R : Nat → ℝ), 6≤n ∧ n≤9 ∧ ElevenCoreContext A n x R ∧
      MaximumAvoiding A (physicalCore n x) (R 4) ∧
      ∀ i j : Fin n, i<j → ∃ k : Fin 4, dist (x i.val) (x j.val)=R k.val := by
  classical
  obtain ⟨D,dA,palette,seed,seedSub,pal,four,sixSeed,_,lo,hi,seedWithin,_,_⟩ := necessary A size few
  obtain ⟨D',_,largest,_,only,_,_,_⟩ := ElevenDeletion.necessary A size few
  have rare : D∈rareDistances A := Finset.mem_filter.mpr ⟨dA,by omega,by omega⟩
  rw [only,Finset.mem_singleton] at rare
  subst D'
  have seedSafe : avoids seed D := by
    intro u hu v hv ne
    exact (Finset.mem_erase.mp (pal ▸ seedWithin u hu v hv ne)).1
  obtain ⟨B,maximum,lower⟩ := maximum_avoiding A seed D seedSub seedSafe
  have sub := maximum.1
  have six : 6≤B.card := sixSeed.trans lower
  have incl : spectrum B⊆palette := by
    intro d hd
    obtain ⟨⟨u,v⟩,edge,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hu,hv,uv⟩ := Finset.mem_offDiag.mp edge
    rw [pal]
    exact Finset.mem_erase.mpr ⟨maximum.2.1 u hu v hv uv,Finset.mem_image.mpr
      ⟨(u,v),Finset.mem_offDiag.mpr ⟨sub hu,sub hv,uv⟩,rfl⟩⟩
  have within (u : Plane) (hu : u∈B) (v : Plane) (hv : v∈B) (ne : u≠v) :
      dist u v∈palette := incl (Finset.mem_image.mpr ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,ne⟩,rfl⟩)
  have nine : B.card≤9 := by
    by_contra! large
    obtain ⟨T,subset,ten⟩ := Finset.exists_subset_card_eq (show 10≤B.card by omega)
    have lo := (NineTenComplete.nine_and_ten.2 T ten).1
    have hi := Finset.card_le_card ((spectrum_mono subset).trans incl)
    omega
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
    rw [lookR,←pal]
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
  have popular (k : Nat) (hk : k<4) : 12≤pairMultiplicity A (R k) := by
    obtain ⟨different,mem⟩ := Finset.mem_erase.mp (old ⟨k,hk⟩)
    by_contra! small
    have h : R k∈rareDistances A := Finset.mem_filter.mpr
      ⟨mem,CollinearRare.realized_pos mem,by omega⟩
    exact different (Finset.mem_singleton.mp (only ▸ h))
  have all (u : Plane) (hu : u∈A) (v : Plane) (hv : v∈A) (ne : u≠v) :
      ∃ k≤4,dist u v=R k := by
    by_cases e : dist u v=D
    · exact ⟨4,le_rfl,e.trans last.symm⟩
    · have mem : dist u v∈spectrum A := Finset.mem_image.mpr
        ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,ne⟩,rfl⟩
      obtain ⟨k,hit⟩ := ranges _ (pal.symm ▸ Finset.mem_erase.mpr ⟨e,mem⟩)
      exact ⟨k.val,k.isLt.le,hit⟩
  refine ⟨B.card,x,R,six,nine,?_,?_,?_⟩
  · refine ⟨size,core.symm ▸ sub,inject,?_,?_,positive,?_,top,all,?_,popular⟩
    · simpa only [core,last] using maximal
    · intro k hk
      rcases lt_or_eq_of_le hk with lt|rfl
      · exact (positive k lt).le
      · exact last.symm ▸ (spectrum_positive dA).le
    · intro i j eq
      rw [lookR,lookR] at eq
      exact short.injective (Subtype.ext eq)
    · simpa only [last] using hi
  · simpa only [core,last] using maximum
  · intro i j lt
    apply ranges
    exact within _ ((lookup i).symm ▸ (positions i).property)
      _ ((lookup j).symm ▸ (positions j).property) (inject _ i.isLt _ j.isLt (show i.val≠j.val from lt.ne))

end Erdos132.ElevenMaximalRoot
#print axioms Erdos132.ElevenMaximalRoot.physical_inputs
