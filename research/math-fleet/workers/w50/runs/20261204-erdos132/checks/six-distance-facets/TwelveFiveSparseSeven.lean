import EvenOrderedTwelve
import ElevenNoExtension
import CanonicalElevenRegular

namespace Erdos132.EvenDiameterTwelve

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.EndpointDeletions (complexChart complexChart_dist regularImage rotation_orbit_eq_fibre)
open Erdos132.CircleChordProgressions renaming sq → chordNormSq
open Erdos132.DiameterFrame (Endpoint cyclic det)
open Erdos132.ElevenRegular (HitsSix regular_from_hits)
open Erdos132.DiameterCycleOrbit (index)

private theorem sqChart (a b : Plane) : chordNormSq (complexChart a-complexChart b)=(dist a b)^2 := by
  have metric (z : ℂ) : chordNormSq z=‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [chordNormSq,pow_two]
  rw [metric,←dist_eq_norm,complexChart_dist]

private theorem monotoneSpectrum {B A : Finset Plane} (sub : B⊆A) : spectrum B⊆spectrum A := by
  intro d hd
  obtain ⟨⟨a,b⟩,edge,eq⟩:=mem_image.mp hd
  obtain ⟨ha,hb,ne⟩:=mem_offDiag.mp edge
  exact mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨sub ha,sub hb,ne⟩,eq⟩

private theorem positiveDistance {A : Finset Plane} {d : ℝ} (mem : d∈spectrum A) : 0<d := by
  obtain ⟨⟨a,b⟩,pair,eq⟩:=mem_image.mp mem
  exact eq ▸ dist_pos.mpr (mem_offDiag.mp pair).2.2

private theorem regular_after_removal (H : Finset Plane) (card : H.card=11)
    (D : ℝ) (v : Fin 5 → ℝ) (sorted : StrictMono v)
    (bound : ∀a∈H,∀b∈H,(dist a b)^2≤D^2)
    (palette : ∀a∈H,∀b∈H,a≠b → ∃c,(dist a b)^2=v c)
    (hits : ∀B⊆H,B.card=6 → D∈spectrum B) : regularImage 11 H := by
  classical
  let e0 : ↥H ≃ Fin 11:=Finset.equivFinOfCardEq card
  let site : Fin 11 ↪ Plane:=⟨fun i=>(e0.symm i).val,Subtype.val_injective.comp e0.symm.injective⟩
  let P:=fun i=>complexChart (site i)
  have mem (i : Fin 11) : site i∈H := (e0.symm i).property
  have any {z : Plane} (hz : z∈H) : ∃i,site i=z := by
    let p : ↥H:=⟨z,hz⟩
    exact ⟨e0 p,congrArg Subtype.val (e0.symm_apply_apply p)⟩
  have h6 : HitsSix P (D^2) := by
    intro T size
    let B:=T.map site
    have sub : B⊆H := by
      intro x hx
      obtain ⟨i,_,rfl⟩:=mem_map.mp hx
      exact mem i
    obtain ⟨⟨x,y⟩,pair,eq⟩:=mem_image.mp (hits B sub (by simpa [B] using size))
    obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp pair
    obtain ⟨i,hi,rfl⟩:=mem_map.mp hx
    obtain ⟨j,hj,rfl⟩:=mem_map.mp hy
    exact ⟨i,hi,j,hj,fun same=>ne (congrArg site same),(sqChart _ _).trans (congrArg (fun x : ℝ=>x^2) eq)⟩
  let T : Finset (Fin 11):={0,1,2,3,4,5}
  obtain ⟨b,_,a,_,different,diam⟩:=h6 T (by decide)
  obtain ⟨e,C,W,u,nz,power,nontrivial,orbit⟩:=regular_from_hits P (complexChart.injective.comp site.injective)
    a b different.symm (D^2) diam (fun i j=>(sqChart _ _).trans_le (bound _ (mem i) _ (mem j))) h6 v sorted (by
      intro i j ne
      obtain ⟨c,eq⟩:=palette _ (mem i) _ (mem j) (site.injective.ne ne)
      exact ⟨c,(sqChart _ _).trans eq⟩)
  have primitive : IsPrimitiveRoot u 11:=isPrimitiveRoot_of_mem_nthRootsFinset (by decide : Nat.Prime 11)
    ((Polynomial.mem_nthRootsFinset (by decide : 0<11) (1:ℂ)).2 power) nontrivial
  have image : H.map complexChart=(range 11).image (fun i=>C+W*u^i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,rfl⟩:=mem_map.mp hz
      obtain ⟨j,rfl⟩:=any hp
      let i:=e.symm j
      refine mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,?_⟩
      have h:=(orbit i.val i.isLt.le).symm
      have atI : index i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      simpa only [atI,e.apply_symm_apply,i,P] using h
    · intro hz
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hz
      exact mem_map.mpr ⟨site (e (index i)),mem _,orbit i (mem_range.mp hi).le⟩
  exact ⟨C,W^11,by rw [image];exact rotation_orbit_eq_fibre (by decide) C W u nz primitive⟩

/-- Twelve planar sites using at most five distances contain seven sites
whose pairs use at most four distances. -/
theorem sparse_seven (A : Finset Plane) (size : A.card=12) (levels : (spectrum A).card≤5) :
    ∃B⊆A,B.card=7 ∧ (spectrum B).card≤4 := by
  classical
  by_contra none
  have dense {B : Finset Plane} (sub : B⊆A) (seven : B.card=7) : spectrum B=spectrum A := by
    apply eq_of_subset_of_card_le (monotoneSpectrum sub)
    by_contra small
    exact none ⟨B,sub,seven,by omega⟩
  obtain ⟨B,subB,has7⟩:=exists_subset_card_eq (s:=A) (show 7≤A.card by omega)
  have big : 5≤(spectrum B).card := by
    by_contra small
    exact none ⟨B,subB,has7,by omega⟩
  have lv : (spectrum A).card=5 := by rw [dense subB has7] at big;omega
  let L:=(spectrum A).orderEmbOfFin lv
  let v:=fun i : Fin 5=>(L i)^2
  let D:=L 4
  have each (i : Fin 5) : L i∈spectrum A:=Finset.orderEmbOfFin_mem _ _ _
  have pos (i : Fin 5) : 0<L i:=positiveDistance (each i)
  have sorted : StrictMono v := by
    intro i j lt
    have x:=L.strictMono lt
    have strictly:=mul_pos (sub_pos.mpr x) (add_pos (pos j) (pos i))
    change (L i)^2<(L j)^2
    nlinarith only [strictly]
  have listed {t : ℝ} (ht : t∈spectrum A) : ∃i,L i=t := by
    let y : ↥(spectrum A):=⟨t,ht⟩
    let iso : Fin 5 ≃o ↥(spectrum A):=(spectrum A).orderIsoOfFin lv
    exact ⟨iso.symm y,congrArg Subtype.val (iso.apply_symm_apply y)⟩
  have palette {a b : Plane} (aIn : a∈A) (bIn : b∈A) (ne : a≠b) : ∃i,(dist a b)^2=v i := by
    have hd : dist a b∈spectrum A:=mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨aIn,bIn,ne⟩,rfl⟩
    obtain ⟨i,eq⟩:=listed hd
    exact ⟨i,congrArg (fun x : ℝ=>x^2) eq.symm⟩
  have bound {a b : Plane} (ha : a∈A) (hb : b∈A) : (dist a b)^2≤D^2 := by
    by_cases eq : a=b
    · subst b
      simpa only [dist_self,zero_pow (by decide : 2≠0)] using sq_nonneg D
    · obtain ⟨i,h⟩:=palette ha hb eq
      exact h.le.trans (sorted.monotone (show i≤4 by omega))
  let enum : ↥A ≃ Site:=Finset.equivFinOfCardEq size
  let site : Site ↪ Plane:=⟨fun i=>(enum.symm i).val,Subtype.val_injective.comp enum.symm.injective⟩
  let p:=fun i=>complexChart (site i)
  have old (i : Site) : site i∈A:=(enum.symm i).property
  have full {z : Plane} (hz : z∈A) : ∃i,site i=z := by
    let y : ↥A:=⟨z,hz⟩
    exact ⟨enum y,congrArg Subtype.val (enum.symm_apply_apply y)⟩
  obtain ⟨⟨x,y⟩,mem,diameter⟩:=mem_image.mp (each 4)
  obtain ⟨hx,hy,ne⟩:=mem_offDiag.mp mem
  obtain ⟨b,eb⟩:=full hx
  obtain ⟨a,ea⟩:=full hy
  have different : a≠b := by intro e;apply ne;rw [←ea,←eb,e]
  have diam : chordNormSq (p b-p a)=v 4 := by
    change chordNormSq (complexChart (site b)-complexChart (site a))=(L 4)^2
    rw [sqChart,eb,ea,diameter]
  have metric (i j : Site) : chordNormSq (p i-p j)≤v 4 := (sqChart _ _).trans_le (bound (old i) (old j))
  obtain ⟨perm,ordered⟩ : ∃e : Site ≃ Site,∀i j k,cyclic i j k →
      Endpoint p (v 4) (e i) → Endpoint p (v 4) (e j) → Endpoint p (v 4) (e k) →
      0<det (p (e j)-p (e i)) (p (e k)-p (e i)) := by
    simpa only [Fintype.card_fin,diam] using
      Erdos132.DiameterFrame.ordered_diameter p (complexChart.injective.comp site.injective) a b different
        (fun i j=>(metric i j).trans_eq diam.symm)
  let Q:=p ∘ perm
  let map:=perm.toEmbedding.trans site
  have actual (i : Site) : map i∈A := old (perm i)
  have orient : ∀i j k,cyclic i j k → Endpoint Q (v 4) i → Endpoint Q (v 4) j → Endpoint Q (v 4) k →
      0<det (Q j-Q i) (Q k-Q i) := by
    intro i j k c hi hj hk
    have transport (u : Site) (h : Endpoint Q (v 4) u) : Endpoint p (v 4) (perm u) := by
      obtain ⟨t,m⟩:=h
      exact ⟨perm t,m⟩
    exact ordered i j k c (transport i hi) (transport j hj) (transport k hk)
  have hits : HitsSeven Q (v 4) := by
    intro T sz
    let S:=T.map map
    have inA : S⊆A := by
      intro t ht
      obtain ⟨u,_,rfl⟩:=mem_map.mp ht
      exact actual u
    have hd : D∈spectrum S := (dense inA (by simpa [S] using sz)).symm ▸ each 4
    obtain ⟨⟨u,w⟩,inS,edge⟩:=mem_image.mp hd
    obtain ⟨iu,iw,apart⟩:=mem_offDiag.mp inS
    obtain ⟨i,hi,rfl⟩:=mem_map.mp iu
    obtain ⟨j,hj,rfl⟩:=mem_map.mp iw
    exact ⟨i,hi,j,hj,fun same=>apart (congrArg map same),(sqChart _ _).trans (congrArg (fun x : ℝ=>x^2) edge)⟩
  obtain ⟨i,avoids⟩:=isolated_of_five Q (complexChart.injective.comp map.injective) v sorted
    (fun u w=>metric (perm u) (perm w)) orient hits (by
      intro u w neq
      obtain ⟨k,eq⟩:=palette (actual u) (actual w) (map.injective.ne neq)
      exact ⟨k,(sqChart _ _).trans eq⟩)
  let z:=map i
  have zIn : z∈A:=actual i
  have absent {w : Plane} (hw : w∈A) (neq : z≠w) : dist z w≠D := by
    obtain ⟨j,ej⟩:=full hw
    let t:=perm.symm j
    have eq : map t=w := by simpa [map,t] using ej
    have apart : i≠t := fun same=>neq ((congrArg map same).trans eq)
    intro far
    apply avoids t apart
    change chordNormSq (complexChart z-complexChart (map t))=D^2
    rw [sqChart,eq,far]
  let H:=A.erase z
  have small : H.card=11 := by rw [show H=A.erase z from rfl,card_erase_of_mem zIn,size]
  have subset : H⊆A:=erase_subset _ _
  have removed {S : Finset Plane} (sub : S⊆H) (six : S.card=6) : D∈spectrum S := by
    have fresh : z∉S := fun hz=>(mem_erase.mp (sub hz)).1 rfl
    have add : insert z S⊆A:=insert_subset zIn (fun q hq=>subset (sub hq))
    have seven : (insert z S).card=7 := by rw [card_insert_of_notMem fresh,six]
    have present : D∈spectrum (insert z S) := (dense add seven).symm ▸ each 4
    obtain ⟨⟨u,w⟩,pair,eq⟩:=mem_image.mp present
    obtain ⟨hu,hw,apart⟩:=mem_offDiag.mp pair
    have uu : u∈S := (mem_insert.mp hu).resolve_left (by
      rintro rfl
      exact absent (add hw) apart eq)
    have ww : w∈S := (mem_insert.mp hw).resolve_left (by
      rintro rfl
      exact absent (add hu) apart.symm ((dist_comm _ _).trans eq))
    exact mem_image.mpr ⟨(u,w),mem_offDiag.mpr ⟨uu,ww,apart⟩,eq⟩
  have regular:=regular_after_removal H small D v sorted
    (fun _ a _ b=>bound (subset a) (subset b)) (fun _ a _ b ne=>palette (subset a) (subset b) ne)
    (fun _ h n=>removed h n)
  exact eleven_no_extension H small regular z (notMem_erase _ _) (by simpa only [H,insert_erase zIn] using levels)

end Erdos132.EvenDiameterTwelve
#print axioms Erdos132.EvenDiameterTwelve.sparse_seven
