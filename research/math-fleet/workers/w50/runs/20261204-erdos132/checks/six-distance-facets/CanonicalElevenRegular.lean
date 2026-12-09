import ElevenRegularGeometry
import RegularOrbitFibre
import Mathlib.Data.Finset.Sort

namespace Erdos132.ElevenRegular

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.EndpointDeletions (complexChart complexChart_dist regularImage rotation_orbit_eq_fibre)
open Erdos132.CircleChordProgressions renaming sq → chordNormSq
open Erdos132.DiameterCycleOrbit (index)

private theorem chart_sq (a b : Plane) :
    chordNormSq (complexChart a-complexChart b)=(dist a b)^2 := by
  have norm_sq (z : ℂ) : chordNormSq z=‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [chordNormSq,pow_two]
  rw [norm_sq,←dist_eq_norm,complexChart_dist]

private theorem spectrum_sub {A B : Finset Plane} (h : B⊆A) : spectrum B⊆spectrum A := by
  intro d hd
  obtain ⟨⟨x,y⟩,member,eq⟩:=mem_image.mp hd
  obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp member
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨h hx,h hy,ne⟩,eq⟩

private theorem distance_positive {A : Finset Plane} {d : ℝ} (hd : d∈spectrum A) : 0<d := by
  obtain ⟨⟨x,y⟩,member,eq⟩:=mem_image.mp hd
  obtain ⟨_,_,ne⟩:=mem_offDiag.mp member
  exact eq ▸ dist_pos.mpr ne

/-- The canonical eleven-site geometry needs only equality of the five-distance
spectra on every six-point restriction. This is precisely the conclusion of
the finite no-sparse-six calculation. -/
theorem regular_of_no_sparse_six (A : Finset Plane) (size : A.card=11)
    (five : (spectrum A).card=5)
    (dense : ∀ B : Finset Plane,B⊆A → B.card=6 → 5≤(spectrum B).card) : regularImage 11 A := by
  classical
  let enum : (↥A) ≃ Fin 11 := Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using size)
  let site : Fin 11 ↪ Plane := ⟨fun i=>(enum.symm i).val,Subtype.val_injective.comp enum.symm.injective⟩
  let P : Fin 11 → ℂ := fun i=>complexChart (site i)
  let L := (spectrum A).orderEmbOfFin five
  let v : Fin 5 → ℝ := fun i=>(L i)^2
  have each (i : Fin 5) : L i∈spectrum A := Finset.orderEmbOfFin_mem _ _ _
  have positive (i : Fin 5) : 0<L i := distance_positive (each i)
  have monotone : StrictMono v := by
    intro i j lt
    have grow:=L.strictMono lt
    have product:=mul_pos (sub_pos.mpr grow) (add_pos (positive j) (positive i))
    change (L i)^2<(L j)^2
    nlinarith only [product]
  have listed (d : ℝ) (hd : d∈spectrum A) : ∃r,L r=d := by
    let y:↥(spectrum A):=⟨d,hd⟩
    let iso:Fin 5 ≃o ↥(spectrum A):=(spectrum A).orderIsoOfFin five
    exact ⟨iso.symm y,congrArg Subtype.val (iso.apply_symm_apply y)⟩
  have insideA (i : Fin 11) : site i∈A := (enum.symm i).property
  have cover {x : Plane} (hx : x∈A) : ∃i,site i=x := by
    let y:↥A:=⟨x,hx⟩
    exact ⟨enum y,congrArg Subtype.val (enum.symm_apply_apply y)⟩
  have palette (i j : Fin 11) (ne : i≠j) : ∃r,chordNormSq (P i-P j)=v r := by
    have mem : dist (site i) (site j)∈spectrum A :=
      mem_image.mpr ⟨(site i,site j),mem_offDiag.mpr ⟨insideA i,insideA j,site.injective.ne ne⟩,rfl⟩
    obtain ⟨r,e⟩:=listed _ mem
    exact ⟨r,(chart_sq _ _).trans (congrArg (fun x : ℝ=>x^2) e.symm)⟩
  have bound (i j : Fin 11) : chordNormSq (P i-P j)≤v 4 := by
    by_cases same : i=j
    · subst j
      simp [v,chordNormSq]
    · obtain ⟨r,h⟩:=palette i j same
      exact h.le.trans (monotone.monotone (show r≤4 by omega))
  have maxMem:=each 4
  obtain ⟨⟨u,w⟩,m,dist⟩:=mem_image.mp maxMem
  obtain ⟨hu,hw,ne⟩:=mem_offDiag.mp m
  obtain ⟨b,eu⟩:=cover hu
  obtain ⟨a,ew⟩:=cover hw
  have ab : a≠b := by
    intro eq
    apply ne
    rw [←eu,←ew,eq]
  have diam : chordNormSq (P b-P a)=v 4 := by
    change chordNormSq (complexChart (site b)-complexChart (site a))=(L 4)^2
    rw [chart_sq,eu,ew,dist]
  have hits : HitsSix P (v 4) := by
    intro T card
    let B:=T.map site
    have sub : B⊆A := by
      intro x hx
      obtain ⟨i,_,rfl⟩:=mem_map.mp hx
      exact insideA i
    have bcard : B.card=6 := by simpa [B] using card
    have all : spectrum B=spectrum A := Finset.eq_of_subset_of_card_le (spectrum_sub sub)
      (by rw [five];exact dense B sub bcard)
    have mem : L 4∈spectrum B := all.symm ▸ each 4
    obtain ⟨⟨x,y⟩,pair,ed⟩:=mem_image.mp mem
    obtain ⟨hx,hy,nxy⟩:=mem_offDiag.mp pair
    obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
    obtain ⟨j,hj,rfl⟩:=mem_map.mp hy
    exact ⟨i,hi,j,hj,(fun eq=>nxy (congrArg site eq)),(chart_sq _ _).trans (congrArg (fun x : ℝ=>x^2) ed)⟩
  obtain ⟨e,C,W,q,nz,period,nontrivial,shape⟩:=
    regular_from_hits P (complexChart.injective.comp site.injective) a b ab (v 4) diam bound hits v monotone palette
  have primitive : IsPrimitiveRoot q 11 := isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 11)
    ((Polynomial.mem_nthRootsFinset (by decide : 0<11) (1:ℂ)).2 period) nontrivial
  have points : A.map complexChart=(range 11).image (fun i=>C+W*q^i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,rfl⟩:=mem_map.mp hz
      obtain ⟨j,rfl⟩:=cover hp
      let i:=e.symm j
      refine mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,?_⟩
      have h := (shape i.val i.isLt.le).symm
      have index_eq : index i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      simpa only [index_eq,e.apply_symm_apply,i,P] using h
    · intro hz
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
      exact mem_map.mpr ⟨site (e (index i)),insideA _,shape i (mem_range.mp hi).le⟩
  refine ⟨C,W^11,?_⟩
  rw [points]
  exact rotation_orbit_eq_fibre (by decide : 11≠0) C W q nz primitive

end Erdos132.ElevenRegular
#print axioms Erdos132.ElevenRegular.regular_of_no_sparse_six
