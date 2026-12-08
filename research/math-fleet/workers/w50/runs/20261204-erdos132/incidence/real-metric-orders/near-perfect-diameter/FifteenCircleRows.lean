import MatchingHoleCount

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.NearPerfectGeometry (saturated_fibers circle_fiber_le_two)
open OMA.S_erdos_132 (pairMultiplicity)

theorem matching_extension_rows (S T : Finset Plane) (sub : T⊆S) {d : ℝ} (pos : 0<d) :
    pairMultiplicity T d+(∑x∈S\T,(T.filter (fun y=>dist x y=d)).card)≤pairMultiplicity S d := by
  let H := S\T
  have dis : Disjoint H T := disjoint_left.mpr (fun _ hx hy=>(mem_sdiff.mp hx).2 hy)
  have full : H∪T=S := by
    ext x
    simp only [H,mem_union,mem_sdiff]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · exact sub h
    · intro h
      by_cases t : x∈T
      · exact Or.inr t
      · exact Or.inl ⟨h,t⟩
  have count := matching_union_count H T dis pos
  rw [full] at count
  change pairMultiplicity T d+(∑x∈H,(T.filter (fun y=>dist x y=d)).card)≤pairMultiplicity S d
  omega

theorem matching_circle_row_le_two (T : Finset Plane) (O x : Plane) (R d : ℝ)
    (ne : x≠O) (circle : ∀z∈T,dist O z=R) :
    (T.filter (fun y=>dist x y=d)).card≤2 := by
  have sub : T.filter (fun y=>dist x y=d)⊆T.filter (fun y=>dist y x^2=d^2) := by
    intro y hy
    obtain ⟨t,e⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨t,congrArg (fun q : ℝ=>q^2) ((dist_comm y x).trans e)⟩
  exact (card_le_card sub).trans (circle_fiber_le_two T O x R (d^2) ne
    (fun z hz=>(dist_comm z O).trans (circle z hz)))

/-- Fifteen cocircular sites with seven chord lengths have two neighbors
of every chord length at every vertex. -/
theorem fifteen_circle_rows (P : Finset Plane) (size : P.card=15) (hues : (spectrum P).card=7)
    (O : Plane) (R : ℝ) (pos : 0<R) (circle : ∀z∈P,dist O z=R)
    (x : Plane) (hx : x∈P) (d : ℝ) (hd : d∈spectrum P) :
    (P.filter (fun y=>dist x y=d)).card=2 := by
  classical
  have ne : x≠O := by intro eq; have h := circle x hx; rw [eq,dist_self] at h; linarith
  let T := P.erase x
  have small : T.card=2*(spectrum P).card := by dsimp only [T];rw [card_erase_of_mem hx,size,hues]
  have allow (y : Plane) (hy : y∈T) : dist x y∈spectrum P := mem_image.mpr
    ⟨(x,y),mem_offDiag.mpr ⟨hx,(mem_erase.mp hy).2,(mem_erase.mp hy).1.symm⟩,rfl⟩
  have rows := saturated_fibers T (spectrum P) (fun y=>dist x y) allow small
    (fun c _=>matching_circle_row_le_two T O x R c ne (fun z hz=>circle z (mem_erase.mp hz).2))
  have eq : P.filter (fun y=>dist x y=d)=T.filter (fun y=>dist x y=d) := by
    ext y
    constructor
    · intro h
      obtain ⟨yp,rad⟩ := mem_filter.mp h
      have sep : y≠x := by
        intro e
        rw [e,dist_self] at rad
        exact (Erdos132.CollinearRare.realized_pos hd).ne rad
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨sep,yp⟩,rad⟩
    · intro h
      obtain ⟨yt,rad⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_erase.mp yt).2,rad⟩
  rw [eq]
  exact rows d hd

/-- Every short chord occurs at least nine times in a twelve-site subset
of a fifteen-site, seven-chord circle; the excess counts hole-hole pairs exactly. -/
theorem fifteen_circle_hole_count (P T : Finset Plane) (sub : T⊆P) (sizeP : P.card=15)
    (sizeT : T.card=12) (hues : (spectrum P).card=7) (O : Plane) (R : ℝ)
    (pos : 0<R) (circle : ∀z∈P,dist O z=R) (d : ℝ) (hd : d∈spectrum P) :
    pairMultiplicity T d=9+pairMultiplicity (P\T) d := by
  have eq := holes_in_two_regular_colour P T sub (Erdos132.CollinearRare.realized_pos hd)
    (fun x hx=>fifteen_circle_rows P sizeP hues O R pos circle x hx d hd)
  rw [card_sdiff_of_subset sub,sizeP,sizeT] at eq
  omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.fifteen_circle_rows
#print axioms Erdos132.NearPerfectMatching.fifteen_circle_hole_count
