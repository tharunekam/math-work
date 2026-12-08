import FifteenCircleRows

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.NearPerfectGeometry (saturated_fibers)
open OMA.S_erdos_132 (pairMultiplicity)

/-- The three physical holes in the order-fifteen enclosure form a scalene
triangle: each of their realized chord lengths occurs at most once. Every
outside observer sees each short length exactly twice on the retained roots. -/
theorem fifteen_circle_sparse_holes (S T P : Finset Plane) (sub : T⊆S) (grid : T⊆P)
    (nS : S.card=15) (nT : T.card=12) (nP : P.card=15)
    (hues : (spectrum S).card=7) (same : spectrum P=spectrum S)
    (O : Plane) (R D : ℝ) (pos : 0<R) (circle : ∀z∈P,dist O z=R)
    (dmem : D∈spectrum S) (core : pairMultiplicity T D=9)
    (free : ∀x∈S\T,∀y∈S,dist x y≠D)
    (mass : ∀d∈(spectrum S).erase D,pairMultiplicity S d=16) :
    (∀x∈S\T,x≠O ∧ ∀d∈(spectrum S).erase D,(T.filter (fun y=>dist x y=d)).card=2) ∧
    (∀d∈spectrum P,pairMultiplicity (P\T) d≤1) := by
  classical
  let E := S\T
  let B := (spectrum S).erase D
  have nE : E.card=3 := by dsimp only [E]; rw [card_sdiff_of_subset sub,nS,nT]
  have nB : B.card=6 := by dsimp only [B]; rw [card_erase_of_mem dmem,hues]
  have pHues : (spectrum P).card=7 := by rw [same,hues]
  have count (d : ℝ) (hd : d∈spectrum P) := fifteen_circle_hole_count P T grid nP nT pHues O R pos circle d hd
  have allow {x y : Plane} (xe : x∈E) (yt : y∈T) : dist x y∈B := by
    obtain ⟨xs,xt⟩ := mem_sdiff.mp xe
    have sep : x≠y := fun e=>xt (e.symm ▸ yt)
    exact mem_erase.mpr ⟨free x xe y (sub yt),mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨xs,sub yt,sep⟩,rfl⟩⟩
  have rows (x : Plane) (xe : x∈E) :
      x≠O ∧ ∀d∈B,(T.filter (fun y=>dist x y=d)).card=2 := by
    have xo : x≠O := by
      intro eq
      have yes : T.Nonempty := card_pos.mp (by omega)
      obtain ⟨y,yt⟩ := yes
      have rad (z : Plane) (zt : z∈T) : dist x z=R := by rw [eq,circle z (grid zt)]
      have used : R∈B := rad y yt ▸ allow xe yt
      have old : R∈spectrum P := same.symm ▸ (mem_erase.mp used).2
      have internal := count R old
      have excess := matching_extension_rows S T sub pos
      have all : T.filter (fun z=>dist x z=R)=T := by ext z; simp only [mem_filter]; exact ⟨And.left,fun zt=>⟨zt,rad z zt⟩⟩
      have each := single_le_sum (fun z (_ : z∈E)=>Nat.zero_le (T.filter (fun y=>dist z y=R)).card) xe
      rw [all,nT] at each
      have frequent := mass R used
      change pairMultiplicity T R+(∑z∈E,(T.filter (fun y=>dist z y=R)).card)≤pairMultiplicity S R at excess
      omega
    refine ⟨xo,?_⟩
    exact saturated_fibers T B (fun y=>dist x y) (fun y yt=>allow xe yt) (by omega)
      (fun c _=>matching_circle_row_le_two T O x R c xo (fun z hz=>circle z (grid hz)))
  refine ⟨rows,?_⟩
  intro d hd
  have internal := count d hd
  by_cases eq : d=D
  · subst d
    omega
  have short : d∈B := mem_erase.mpr ⟨eq,same ▸ hd⟩
  have total := matching_extension_rows S T sub (Erdos132.CollinearRare.realized_pos hd)
  have six : (∑z∈E,(T.filter (fun y=>dist z y=d)).card)=6 := by
    calc
      _ = ∑_z∈E,2 := sum_congr rfl (fun z hz=>(rows z hz).2 d short)
      _ = _ := by simp [nE]
  change pairMultiplicity T d+(∑z∈E,(T.filter (fun y=>dist z y=d)).card)≤pairMultiplicity S d at total
  rw [six,mass d short] at total
  omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.fifteen_circle_sparse_holes
