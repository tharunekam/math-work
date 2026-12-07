import OptionalCircleProfile
import SixthRootEdges

namespace Erdos132.FiveCircleEnclosure
open Finset CircleRootEnclosure RegularCoreRecognition
open CircleIncidence (Plane)
open RegularRingCoordinates (chart site rootValue)
open TwoRingGeometry (spectrum)
open PinnedIncidences (edges)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical Pointwise

private theorem large_radius {B : Finset Plane} {o : Plane} {r : ℝ}
    (hr : 0<r) (circle : ∀y∈B,dist o y=r) (four : B.card=4)
    (rare : (rareDistances (insert o B)).card=2) :
    r∈spectrum B ∧ 2≤pairMultiplicity B r ∧ (units B o/units B o).card≤7 := by
  classical
  have someB : B.Nonempty := card_pos.mp (by omega)
  have min:=CircleSharpDefect.circle_half hr circle someB
  have included : (rareDistances B).card≤(spectrum B).card := card_le_card (filter_subset _ _)
  have used : r∈spectrum B := by
    by_contra no
    have all:=card_le_card (CircleSharpDefect.radius_rare_of_absent hr circle someB no)
    rw [card_insert_of_notMem no] at all
    omega
  have partial:=card_le_card (CircleSharpDefect.original_rare circle)
  rw [card_erase_of_mem used] at partial
  have quotient:=quotient_card hr circle
  have cardX:=units_card hr circle
  refine ⟨used,?_,by omega⟩
  by_contra fail
  have few : pairMultiplicity B r≤1 := by omega
  have exactSet:=OptionalCircleProfile.rare_set hr circle someB
  rw [if_pos few,union_singleton,insert_erase used] at exactSet
  have card:=congrArg Finset.card exactSet
  have d:=CircleOrderSix.six_dvd_period hr circle used (by omega)
  obtain ⟨q,hq,_⟩:=CircleOrderSix.radius_quotient hr circle used
  have pos:=card_pos.mpr ⟨q,hq⟩
  omega

private theorem direction_chord {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) {u v : Plane} (hu : u∈B) (hv : v∈B) (rad : dist u v=r) :
    ‖((encode o u/encode o v:ℂˣ):ℂ)‖=1 ∧ ‖((encode o u/encode o v:ℂˣ):ℂ)-1‖=1 := by
  have membership : encode o u/encode o v∈units B o/units B o :=
    mem_div.mpr ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,rfl⟩
  refine ⟨(data_quotient hr circle membership).1,?_⟩
  have ry:=(relative_norm o v).trans (circle v hv)
  have nz : relative o v≠0 := fun e=>by rw [e,norm_zero] at ry;linarith
  have fact : relative o u-relative o v=
      (((encode o u/encode o v:ℂˣ):ℂ)-1)*relative o v := by
    rw [Units.val_div_eq_div_val,value hr circle hu,value hr circle hv]
    field_simp [nz] <;> ring
  have len:=congrArg norm fact
  rw [relative_chord,norm_mul,ry,rad] at len
  exact mul_right_cancel₀ hr.ne' (len.symm.trans (one_mul r).symm)

private theorem second {B : Finset Plane} {r : ℝ} {x y : Plane}
    (many : 2≤pairMultiplicity B r) :
    ∃p∈B,∃v∈B, p≠v ∧ dist p v=r ∧ (p,v)≠(x,y) ∧ (p,v)≠(y,x) := by
  classical
  by_contra no
  have sub : edges B r⊆{(x,y),(y,x)} := by
    rintro ⟨p,v⟩ h
    obtain ⟨off,atR⟩:=mem_filter.mp h
    obtain ⟨hp,hv,ne⟩:=mem_offDiag.mp off
    by_cases direct : (p,v)=(x,y)
    · exact mem_insert.mpr (Or.inl direct)
    by_cases reverse : (p,v)=(y,x)
    · exact mem_insert_of_mem (mem_singleton.mpr reverse)
    exact (no ⟨p,hp,v,hv,ne,atR,direct,reverse⟩).elim
  have cap:=(card_le_card sub).trans card_le_two
  rw [PinnedIncidences.twice_multiplicity] at cap
  omega

/-- The four original radial points of an actual five-site, two-rare-label
extremizer fit in a regular dodecagon about the prescribed center and radius.
All real coordinates are arbitrary before the two common-length edges are chosen. -/
theorem dodecagon {B : Finset Plane} {o : Plane} {r : ℝ} (hr : 0<r)
    (circle : ∀y∈B,dist o y=r) (four : B.card=4) (rare : (rareDistances (insert o B)).card=2) :
    ∃a : ℂ, ∃ha : a≠0, ‖a‖=r ∧ B⊆polygonOf 12 (by decide) (chart.symm o) a ha := by
  classical
  obtain ⟨old,many,bound⟩:=large_radius hr circle four rare
  obtain ⟨⟨x,y⟩,off,length⟩:=mem_image.mp old
  obtain ⟨hx,hy,_⟩:=mem_offDiag.mp off
  change dist x y=r at length
  obtain ⟨p,hp,v,hv,_,other,direct,reverse⟩:=second (x:=x) (y:=y) many
  let z:=encode o y/encode o x
  let b:=encode o v/encode o p
  have zc:=direction_chord hr circle hy hx ((dist_comm y x).trans length)
  have bc:=direction_chord hr circle hv hp ((dist_comm v p).trans other)
  have primitive:=CircleOrderSix.equilateral_primitive zc.1 zc.2
  have pr : IsPrimitiveRoot z 6 := by
    refine ⟨Units.ext ?_,?_⟩
    · simpa only [Units.val_pow_eq_pow_val,Units.val_one] using primitive.pow_eq_one
    · intro k pow
      apply primitive.dvd_of_pow_eq_one
      simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg (fun q : ℂˣ=>(q:ℂ)) pow
  have alternative : z=b ∨ z=b⁻¹ := same_chord zc.1 bc.1 (zc.2.trans bc.2.symm)
  obtain ⟨l,hl,s,hs,aligned,distinct⟩ : ∃l∈B,∃s∈B,
      z=encode o s/encode o l ∧ (l,s)≠(x,y) := by
    rcases alternative with a|a
    · exact ⟨p,hp,v,hv,a,direct⟩
    · refine ⟨v,hv,p,hp,?_,fun e=>reverse (Prod.swap_injective (show (p,v).swap=(y,x).swap from e))⟩
      calc
        z=b⁻¹ := a
        _=encode o p/encode o v := by dsimp only [b];group
  have inject {i j : Plane} (hi : i∈B) (hj : j∈B) (eq : encode o i=encode o j) : i=j :=
    relative_inj o (by simpa only [value hr circle hi,value hr circle hj] using
      congrArg (fun q : ℂˣ=>(q:ℂ)) eq)
  let X:=units B o
  let S:=X.image (fun u=>u/encode o x)
  let w:=encode o l/encode o x
  have idx (i : Plane) (hi : i∈B) : encode o i/encode o x∈S :=
    mem_image_of_mem _ (mem_image_of_mem _ hi)
  have wx : w≠1 := by
    intro eq
    have lx : l=x := inject hl hx (div_eq_one.mp eq)
    have same : encode o y/encode o x=encode o s/encode o x := by simpa only [z,lx] using aligned
    have sy : s=y := (inject hy hs (mul_right_cancel (by simpa only [div_eq_mul_inv] using same))).symm
    exact distinct (Prod.ext lx sy)
  have mult : w*z=encode o s/encode o x := calc
    _=(encode o l/encode o x)*(encode o s/encode o l) := congrArg (fun q=>w*q) aligned
    _=_ := by simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
  have src : S.card=4 := by
    rw [S,card_image_of_injective _ (fun _ _ e=>mul_right_cancel (by simpa only [div_eq_mul_inv] using e))]
    exact (units_card hr circle).trans four
  have cap : (S/S).card≤7 := by rw [S,SixthRootEdges.translated_quotients];exact bound
  have bounded:=SixthRootEdges.four_sites S pr (by simpa only [div_self] using idx x hx)
    (idx y hy) (idx l hl) (mult.symm ▸ idx s hs) wx src cap
  let a:=relative o x
  have ar : ‖a‖=r := (relative_norm o x).trans (circle x hx)
  have ha : a≠0 := fun e=>by rw [e,norm_zero] at ar;linarith
  refine ⟨a,ha,ar,?_⟩
  intro i hi
  let q:=encode o i/encode o x
  have pow : q^12=1 := bounded q (idx i hi)
  let u : rootsOfUnity 12 ℂ := ⟨q,(mem_rootsOfUnity 12 q).mpr pow⟩
  refine mem_map.mpr ⟨u,mem_univ _,?_⟩
  change chart (chart.symm o+a*(q:ℂ))=i
  have ev : (q:ℂ)=relative o i/a := by
    dsimp only [q,a]
    rw [Units.val_div_eq_div_val,value hr circle hi,value hr circle hx]
  rw [ev]
  have cancel : a*(relative o i/a)=relative o i := by field_simp [ha]
  rw [cancel]
  have convert : chart.symm o+relative o i=chart.symm i := by dsimp only [relative];ring
  rw [convert,chart.apply_symm_apply]

end Erdos132.FiveCircleEnclosure
#print axioms Erdos132.FiveCircleEnclosure.dodecagon
