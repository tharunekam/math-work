import TwelveDeletedDiameter
import TwelveFiveColours
import CappedElevenRechart
import AmalgamationLevel7
import AmalgamationLevel9

namespace Erdos132.CappedEleven

open Finset Erdos132.PlanarGram (Plane)
open Erdos132.NineTenReduction (spectrum)
open Erdos132.FieldTables (physicalCore mem_physicalCore MaximumAvoiding avoids)
open Erdos132.FieldTables.CatalogueWord (word)
open Erdos132.Coverage.Catalogue (Id)
open Erdos132.PatternRestriction (Colouring Realizable)
open Erdos132.DiameterIndependentHalf (Upper)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

private theorem spectrum_positive {A : Finset Plane} {d : ℝ} (hd : d∈spectrum A) : 0<d := by
  obtain ⟨⟨a,b⟩,edge,e⟩ := Finset.mem_image.mp hd
  exact e ▸ dist_pos.mpr (Finset.mem_offDiag.mp edge).2.2

private theorem diameter_data {A : Finset Plane} (many : 1<A.card) :
    ∃ D, D∈spectrum A ∧ 0<D ∧ Upper A D := by
  classical
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp many
  have non : (spectrum A).Nonempty := ⟨dist p q,mem_image.mpr
    ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,ne⟩,rfl⟩⟩
  let D := (spectrum A).max' non
  have mem : D∈spectrum A := max'_mem _ _
  have positive := spectrum_positive mem
  refine ⟨D,mem,positive,?_⟩
  intro x hx y hy
  by_cases eq : x=y
  · simpa only [eq,dist_self] using positive.le
  · exact le_max' _ _ (mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,eq⟩,rfl⟩)

/-- Enumerate a maximum diameter-free subset of an eleven-site deletion.
Its four shorter radii and the remaining top radius form the capped context. -/
private theorem context_of_maximum (A B : Finset Plane) (size : A.card=11)
    (D : ℝ) (dA : D∈spectrum A) (ceiling : Upper A D) (five : (spectrum A).card=5)
    (maximum : MaximumAvoiding A B D) (capped : ∀r,pairMultiplicity A r≤13) :
    ∃ (x : Nat → Plane) (R : Nat → ℝ), Context A B.card x R ∧
      MaximumAvoiding A (physicalCore B.card x) (R 4) ∧
      ∀ i j : Fin B.card, i<j → ∃ k : Fin 4, dist (x i.val) (x j.val)=R k.val := by
  classical
  have sub := maximum.1
  let palette := (spectrum A).erase D
  have four : palette.card=4 := by
    change ((spectrum A).erase D).card=4
    rw [card_erase_of_mem dA,five]
  have largest (d : ℝ) (h : d∈spectrum A) : d≤D := by
    obtain ⟨⟨a,b⟩,mem,rfl⟩ := mem_image.mp h
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp mem
    exact ceiling a ha b hb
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
  have all (u : Plane) (hu : u∈A) (v : Plane) (hv : v∈A) (ne : u≠v) :
      ∃ k≤4,dist u v=R k := by
    by_cases e : dist u v=D
    · exact ⟨4,le_rfl,e.trans last.symm⟩
    · have mem : dist u v∈spectrum A := Finset.mem_image.mpr
        ⟨(u,v),Finset.mem_offDiag.mpr ⟨hu,hv,ne⟩,rfl⟩
      obtain ⟨k,hit⟩ := ranges _ (Finset.mem_erase.mpr ⟨e,mem⟩)
      exact ⟨k.val,k.isLt.le,hit⟩
  refine ⟨x,R,?_,?_,?_⟩
  · refine ⟨size,core.symm ▸ sub,inject,?_,?_,positive,?_,top,all,capped⟩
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


private theorem model_cases
    (seven : ∀ j : Id, 5471≤j.val → j.val≤5506 → RootExcluded 7 (word 7 j))
    (eight : ∀ j : Id, 5507≤j.val → j.val≤5520 → RootExcluded 8 (word 8 j))
    (nine : ∀ j : Id, 5521≤j.val → j.val≤5524 → RootExcluded 9 (word 9 j))
    {A : Finset Plane} {n : Nat} {x : Nat → Plane} {R : Nat → ℝ}
    (sizes : n=7 ∨ n=8 ∨ n=9) (ctx : Context A n x R)
    (largest : MaximumAvoiding A (physicalCore n x) (R 4))
    (short : ∀i j : Fin n,i<j → ∃k : Fin 4,dist (x i.val) (x j.val)=R k.val) : False := by
  classical
  let d : Colouring n 4 := fun i j => if h : i<j then Classical.choose (short i j h) else 0
  have measured (i j : Fin n) (lt : i<j) : dist (x i.val) (x j.val)=R (d i j).val := by
    simpa only [d,dif_pos lt] using Classical.choose_spec (short i j lt)
  have real : Realizable d := by
    refine ⟨fun i => x i.val,fun k => (R k.val)^2,?_,ctx.square_injective,?_⟩
    · intro i j eq
      apply Fin.ext
      by_contra ne
      exact ctx.distinct i.val i.isLt j.val j.isLt ne eq
    · intro i j lt
      exact congrArg (fun a : ℝ => a^2) (measured i j lt)
  rcases sizes with rfl|rfl|rfl
  · obtain ⟨j,lo,hi,⟨e⟩⟩ := Erdos132.Amalgamation.seven_models d real
    exact eliminate_embedding ctx largest d measured (Or.inr (Or.inl ⟨rfl,lo,hi⟩)) e (seven j lo hi)
  · obtain ⟨j,lo,hi,⟨e⟩⟩ := Erdos132.Amalgamation.eight_models d real
    exact eliminate_embedding ctx largest d measured (Or.inr (Or.inr (Or.inl ⟨rfl,lo,hi⟩))) e (eight j lo hi)
  · obtain ⟨j,lo,hi,⟨e⟩⟩ := Erdos132.Amalgamation.nine_models d real
    exact eliminate_embedding ctx largest d measured (Or.inr (Or.inr (Or.inr ⟨rfl,lo,hi⟩))) e (nine j lo hi)

/-- Closing the 54 exceptional capped-deletion roots gives the unconditional
two-rare inequality in the original canonical definition for twelve sites. -/
theorem twelve_of_capped_roots
    (seven : ∀ j : Id, 5471≤j.val → j.val≤5506 → RootExcluded 7 (word 7 j))
    (eight : ∀ j : Id, 5507≤j.val → j.val≤5520 → RootExcluded 8 (word 8 j))
    (nine : ∀ j : Id, 5521≤j.val → j.val≤5524 → RootExcluded 9 (word 9 j))
    (A : Finset Plane) (size : A.card=12) : 2 ≤ (rareDistances A).card := by
  classical
  by_contra! small
  have few : (rareDistances A).card≤1 := by omega
  obtain ⟨D,used,pos,upper⟩ := diameter_data (A:=A) (by omega)
  have rare : D∈rareDistances A := mem_filter.mpr
    ⟨used,Erdos132.CollinearRare.realized_pos used,Erdos132.OddDiameterExceptions.diameter_cap upper⟩
  rcases Erdos132.TwelveReduction.dichotomy A size used pos upper few with low | high
  · have num : (spectrum A).card=5 := low.1
    have enough := Erdos132.TwelvePhysical.five_colours A size num.le
    omega
  · obtain ⟨six,_,freq,u,hu,bs,sp⟩ := high
    let B := A.erase u
    have bsize : B.card=11 := bs
    have sub : B⊆A := erase_subset u A
    have exactSpectrum : spectrum B = (spectrum A).erase D := sp
    have sixA : (spectrum A).card=6 := six
    have five : (spectrum B).card=5 := by rw [exactSpectrum,card_erase_of_mem used,sixA]
    have missing : D∉spectrum B := by simp [exactSpectrum]
    have capped (r : ℝ) : pairMultiplicity B r≤13 := by
      by_cases hr : r∈spectrum B
      · have short : r∈(spectrum A).erase D := exactSpectrum ▸ hr
        exact (Erdos132.DiameterSeparation.multiplicity_mono sub r).trans (freq r short).le
      · have empty : B.offDiag.filter (fun p => dist p.1 p.2=r)=∅ := by
          ext p
          constructor
          · intro hp
            obtain ⟨off,eq⟩ := mem_filter.mp hp
            exact False.elim (hr (mem_image.mpr ⟨p,off,eq⟩))
          · simp
        simp [pairMultiplicity,empty]
    obtain ⟨d,bd,_,bu⟩ := diameter_data (A:=B) (by omega)
    obtain ⟨H,subH,szH,safeH⟩ := Erdos132.TwelveReduction.seven_in_deletion
      size bsize sub few rare missing bu five.le
    obtain ⟨C,best,larger⟩ := Erdos132.FieldTables.maximum_avoiding B H d subH safeH
    have lowC : 7≤C.card := by omega
    have contained : spectrum C ⊆ (spectrum B).erase d := by
      intro r hr
      apply mem_erase.mpr
      refine ⟨?_,Erdos132.NearConvex.spectrum_mono best.1 hr⟩
      obtain ⟨⟨u,v⟩,edge,hit⟩ := mem_image.mp hr
      obtain ⟨cu,cv,ne⟩ := mem_offDiag.mp edge
      exact fun eq => best.2.1 u cu v cv ne (hit.trans eq)
    have four : (spectrum C).card≤4 := by
      have bound := card_le_card contained
      rw [card_erase_of_mem bd,five] at bound
      exact bound
    have highC : C.card<10 := by
      by_contra! big
      obtain ⟨T,tc,ts⟩ := exists_subset_card_eq big
      have minFive := (Erdos132.NineTenComplete.nine_and_ten.2 T ts).1
      have cap := card_le_card (Erdos132.NearConvex.spectrum_mono tc)
      change 5≤(spectrum T).card at minFive
      change (spectrum T).card≤(spectrum C).card at cap
      omega
    obtain ⟨x,R,ctx,maximal,short⟩ := context_of_maximum B C bsize d bd bu five best capped
    exact model_cases seven eight nine (by omega) ctx maximal short

#print axioms Erdos132.CappedEleven.twelve_of_capped_roots

end Erdos132.CappedEleven
