import OddGridPhysicalObserver
import FifteenCircleRows

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical Pointwise BigOperators
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.CircleRootEnclosure (units polygonOf)
open Erdos132.RegularRingCoordinates (chart)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- A longest non-antipodal chord on a nonempty circle forces odd order
whenever its actual angular quotient set is a finite group. -/
theorem odd_diameter_quotient {T : Finset Plane} {O : Plane} {R D : ℝ}
    (pos : 0<R) (circle : ∀z∈T,dist O z=R) (live : T.Nonempty)
    (small : 2*(units T O / units T O).card<3*(units T O).card)
    (upper : ∀p∈T,∀q∈T,dist p q≤D) (strict : D<2*R) :
    ¬Even (units T O / units T O).card := by
  classical
  intro even
  let X := units T O
  have nonempty : X.Nonempty := by
    obtain ⟨z,hz⟩ := live
    exact ⟨_,mem_image_of_mem _ hz⟩
  have pow : (-1:ℂˣ)^(X/X).card=1 := even.neg_one_pow
  have inQ := (Erdos132.CircleRootEnclosure.quotient_iff_pow X nonempty small (-1)).mpr pow
  have nontriv : (-1:ℂˣ)≠1 := by
    intro eq
    have e := congrArg (fun t : ℂˣ=>(t:ℂ)) eq
    norm_num at e
  have chord := (Erdos132.CircleRootEnclosure.data_quotient pos circle inQ).2 nontriv
  obtain ⟨⟨p,q⟩,edge,rad⟩ := mem_image.mp chord
  obtain ⟨pt,qt,_⟩ := mem_offDiag.mp edge
  have two : ‖((-1:ℂˣ):ℂ)-1‖=2 := by
    change ‖(-1:ℂ)-1‖=2
    rw [show (-1:ℂ)-1=-(2:ℂ) by ring,norm_neg];norm_num
  change dist p q=R*‖((-1:ℂˣ):ℂ)-1‖ at rad
  rw [two] at rad
  linarith [upper p pt q qt]

/-- At thirteen physical sites the longest non-antipodal core chord forces
a regular thirteen-root enclosure, seven or eight diameters, and at least
two observers having no diameter to the ten retained roots. -/
theorem five_diameter_nonantipodal_data (S : Finset Plane) (size : S.card=13) (D : ℝ)
    (a : (Fin 5 × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1)
    (O : Plane) (R : ℝ) (circle : ∀p∈ends a,dist O p=R) (off : D≠2*R) :
    (units (ends a) O / units (ends a) O).card=13 ∧
    spectrum (ends a)=spectrum S ∧ 7≤pairMultiplicity (ends a) D ∧ pairMultiplicity S D≤8 ∧
    (∀d∈(spectrum S).erase D,pairMultiplicity S d≤15) ∧
    2≤((S\ends a).filter (fun x=>∀y∈ends a,dist x y≠D)).card ∧
    ∃b : ℂ,∃ hb : b≠0, ‖b‖=R ∧ ends a⊆polygonOf 13 (by decide) (chart.symm O) b hb := by
  classical
  let T := ends a
  let E := S\T
  have cardT : T.card=10 := ends_card a
  have sub : T⊆S := ends_subset inside
  have cardE : E.card=3 := by dsimp only [E];rw [card_sdiff_of_subset sub,size,cardT]
  obtain ⟨palette,_,few,slack,high⟩ := three_unmatched_surplus S 5 (by decide) size D a inside pairs upper scarce
  let i : Fin 5 := 0
  have hx : a (i,false)∈T := end_mem a _
  have hy : a (i,true)∈T := end_mem a _
  have sep : a (i,false)≠a (i,true) := fun e=>Bool.false_ne_true (congrArg Prod.snd (a.injective e))
  have dp : 0<D := (pairs i) ▸ dist_pos.mpr sep
  have tri := dist_triangle (a (i,false)) O (a (i,true))
  rw [pairs i,dist_comm (a (i,false)) O,circle _ hx,circle _ hy] at tri
  have pos : 0<R := by linarith
  have lower := nonantipodal_quotient_multiplicity (S:=T) (T:=T) Subset.rfl pos circle hx hy sep
    (fun h=>off ((pairs i).symm.trans h))
  rw [pairs i,cardT] at lower
  have pal := card_le_card (matching_spectrum_mono sub)
  have cap := Erdos132.CircleRootEnclosure.quotient_card pos circle
  change (units T O / units T O).card≤2*(spectrum T).card+1 at cap
  have mono := card_le_card (matching_edges_mono sub D)
  rw [Erdos132.PinnedIncidences.twice_multiplicity,Erdos132.PinnedIncidences.twice_multiplicity] at mono
  have n : (units T O).card=10 := (Erdos132.CircleRootEnclosure.units_card pos circle).trans cardT
  have small : 2*(units T O / units T O).card<3*(units T O).card := by omega
  have live : T.Nonempty := ⟨_,hx⟩
  have odd := odd_diameter_quotient pos circle live small (fun p hp q hq=>upper p (sub hp) q (sub hq))
    (by linarith [lt_of_le_of_ne tri off] : D<2*R)
  have period : (units T O / units T O).card=13 := by
    by_contra ne
    have twelve : (units T O / units T O).card=12 := by omega
    exact odd (by rw [twelve];decide)
  have core : 7≤pairMultiplicity T D := by omega
  have total := matching_extension_rows S T sub dp
  let row (x : Plane) := (T.filter (fun y=>dist x y=D)).card
  change pairMultiplicity T D+(∑x∈E,row x)≤pairMultiplicity S D at total
  have rowSum : (∑x∈E,row x)≤1 := by omega
  refine ⟨period,eq_of_subset_of_card_le (matching_spectrum_mono sub) (by omega),core,few,?_,?_,?_⟩
  · intro d hd
    have each := single_le_sum (fun e (_ : e∈(spectrum S).erase D)=>Nat.zero_le (pairMultiplicity S e-(S.card+1))) hd
    omega
  · have charge : (E.filter (fun x=>0<row x)).card≤∑x∈E,row x := by
      calc
        _ = ∑x∈E,if 0<row x then 1 else 0 := by rw [←sum_filter];simp
        _ ≤ _ := sum_le_sum (fun x _=>by split <;> omega)
    have split := card_filter_add_card_filter_not (s:=E) (fun x=>0<row x)
    have free : E.filter (fun x=>¬0<row x)=E.filter (fun x=>∀y∈T,dist x y≠D) := by
      ext x
      simp only [mem_filter]
      constructor
      · rintro ⟨xe,zero⟩
        refine ⟨xe,fun y yt hit=>zero (card_pos.mpr ⟨y,mem_filter.mpr ⟨yt,hit⟩⟩)⟩
      · rintro ⟨xe,no⟩
        refine ⟨xe,?_⟩
        intro h
        obtain ⟨y,hy⟩ := card_pos.mp h
        exact no y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    rw [free] at split
    change 2≤(E.filter (fun x=>∀y∈T,dist x y≠D)).card
    omega
  · obtain ⟨hn,b,hb,norm,placement,_⟩ := Erdos132.CircleRootEnclosure.cover_with_full_spectrum pos circle live small
    have transport (k : ℕ) (eq : k=13) (hk : 0<k) (p : T⊆polygonOf k hk (chart.symm O) b hb) :
        T⊆polygonOf 13 (by decide) (chart.symm O) b hb := by subst k;exact p
    exact ⟨b,hb,norm,transport _ period hn placement⟩

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.odd_diameter_quotient
#print axioms Erdos132.NearPerfectMatching.five_diameter_nonantipodal_data
