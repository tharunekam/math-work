import MissingCircleShortPalette
import FiveDiameterNonantipodal
import ThreeUnmatchedConcyclicSixUp

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.NearPerfectGeometry
open Erdos132.DiametralSites (endpoints)
open OMA.S_erdos_132 (rareDistances)

/-- The remaining concentric subcase at five matched rods, and the same
direct geometric argument for every larger concentric matching. -/
theorem three_unmatched_concentric_five_up (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (O : Plane) (circle : ∀p∈ends a,dist p O=D/2) :
    2≤(rareDistances S).card := by
  classical
  by_cases same : spectrum (ends a)=spectrum S
  · exact three_unmatched_concentric_full S m many size D a inside pairs upper O circle same
  by_contra! failed
  have scarce : (rareDistances S).card≤1 := by omega
  let T := ends a
  let R := D/2
  have dR : 2*R=D := by dsimp [R];ring
  have nT : T.card=2*m := ends_card a
  have sub : T⊆S := ends_subset inside
  have three : (S\T).card=3 := by rw [card_sdiff_of_subset sub,size,nT];omega
  let i : Fin m := ⟨0,by omega⟩
  have sep : a (i,false)≠a (i,true) := fun e=>Bool.false_ne_true (congrArg Prod.snd (a.injective e))
  have posD : 0<D := (pairs i) ▸ dist_pos.mpr sep
  have pos : 0<R := by dsimp [R];linarith
  have dm : D∈spectrum T := mem_image.mpr ⟨(a (i,false),a (i,true)),
    mem_offDiag.mpr ⟨end_mem a _,end_mem a _,sep⟩,pairs i⟩
  obtain ⟨count,_,_,_,high⟩ := three_unmatched_surplus S m many size D a inside pairs upper scarce
  obtain ⟨newRadius,palette⟩ := missing_circle_short_palette sub three O R D pos circle dm
    (fun d hd=>by have h := (high d hd).1;omega) same
  let A := shortSquares T D
  have capA : (insert (R^2) A).card=m := by
    rw [←palette,matching_short_squares_card,card_erase_of_mem (matching_spectrum_mono sub dm),count]
    omega
  have cov := covered_ends pairs
  have anti (p : Plane) (hp : p∈T) : O+O-p∈T := by
    obtain ⟨q,hq,len⟩ := cov p hp
    have e := opposite_distance_sum q p O
    rw [dist_comm q p,len,circle p hp,circle q hq] at e
    have zero : dist q (O+O-p)^2=0 := by nlinarith only [e]
    have eq : q=O+O-p := dist_eq_zero.mp (by simpa using zero)
    exact eq ▸ hq
  obtain ⟨p,hp,q,hq,apart,short⟩ := nine_circle_short_chord T (by omega) O R pos circle
  have smallChord : ∃c∈A,c<R^2 := ⟨_,short_square_edge hp hq apart
    (by intro e; rw [e] at short;linarith only [short,dR,pos]),
    (sq_lt_sq₀ dist_nonneg pos.le).mpr short⟩
  have old (c : ℝ) (hc : c∈A) : (2*R)^2-c∈A := by
    have u (x : Plane) (hx : x∈T) (y : Plane) (hy : y∈T) : dist x y≤2*R := by
      rw [dR];exact upper x (sub hx) y (sub hy)
    have cs : c∈shortSquares T (2*R) := by rw [dR];exact hc
    have result := complementary_internal_chords T O R pos circle anti u c cs
    rw [dR] at result ⊢
    exact result
  have nfree := (diameter_free_cardinality S D (by omega) posD upper scarce).1
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (show 1<(S\endpoints S D).card by omega)
  obtain ⟨x,hx,xo⟩ : ∃x∈S\endpoints S D,x≠O := by
    by_cases eq : u=O
    · exact ⟨v,hv,fun h=>uv (eq.trans h.symm)⟩
    · exact ⟨u,hu,eq⟩
  obtain ⟨xs,notEnd⟩ := mem_sdiff.mp hx
  have free (z : Plane) (zs : z∈S) : dist x z≠D :=
    fun hit=>notEnd (mem_filter.mpr ⟨xs,z,zs,hit⟩)
  have out : x∉T := by
    intro xt
    obtain ⟨q,hq,e⟩ := cov x xt
    exact free q (sub hq) e
  apply xo
  apply antipodal_radius_cannot_be_only_new T O x R pos circle anti A newRadius smallChord old (by omega)
  intro z hz
  rw [←palette]
  exact short_square_edge (sub hz) xs (fun eq=>out (eq ▸ hz))
    (fun eq=>free z (sub hz) ((dist_comm x z).trans eq))

/-- For every odd physical set with three sites outside five or more matched
diameters, a single circle through all matched endpoints yields two rare distances. -/
theorem three_unmatched_concyclic_five_up (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (O : Plane) (R : ℝ)
    (circle : ∀p∈ends a,dist p O=R) : 2≤(rareDistances S).card := by
  by_cases six : 6≤m
  · exact three_unmatched_concyclic_six_up S m six size D a inside pairs upper O R circle
  have five : m=5 := by omega
  subst m
  by_cases anti : D=2*R
  · apply three_unmatched_concentric_five_up S 5 (by decide) size D a inside pairs upper O
    intro z hz
    rw [circle z hz,anti]
    ring
  · exact five_diameter_nonantipodal S size D a inside pairs upper O R
      (fun z hz=>(dist_comm O z).trans (circle z hz)) anti

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.three_unmatched_concentric_five_up
#print axioms Erdos132.NearPerfectMatching.three_unmatched_concyclic_five_up
