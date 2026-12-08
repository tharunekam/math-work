import FiveDiameterOddCircleData

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical Pointwise BigOperators
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.CircleRootEnclosure (units)
open Erdos132.RegularRingCoordinates (chart polygon)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Ten matched endpoints on a circle whose largest chord is not an
antipodal chord already force two rare distances among thirteen sites. -/
theorem five_diameter_nonantipodal (S : Finset Plane) (size : S.card=13) (D : ℝ)
    (a : (Fin 5 × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (O : Plane) (R : ℝ)
    (circle : ∀p∈ends a,dist O p=R) (off : D≠2*R) : 2≤(rareDistances S).card := by
  classical
  by_contra! failed
  have scarce : (rareDistances S).card≤1 := by omega
  obtain ⟨period,same,_,_,cap,good,b,hb,scale,grid⟩ :=
    five_diameter_nonantipodal_data S size D a inside pairs upper scarce O R circle off
  let T := ends a
  let E := S\T
  let L := (spectrum S).erase D
  let G := E.filter (fun x=>∀y∈T,dist x y≠D)
  have sub : T⊆S := ends_subset inside
  have cardT : T.card=10 := ends_card a
  have pos : 0<R := scale ▸ norm_pos_iff.mpr hb
  let i : Fin 5 := 0
  have sep : a (i,false)≠a (i,true) := fun e=>Bool.false_ne_true (congrArg Prod.snd (a.injective e))
  have dmem : D∈spectrum S := mem_image.mpr ⟨(a (i,false),a (i,true)),
    mem_offDiag.mpr ⟨inside _,inside _,sep⟩,pairs i⟩
  obtain ⟨palette,_⟩ := three_unmatched_surplus S 5 (by decide) size D a inside pairs upper scarce
  have cardL : L.card=5 := by dsimp only [L];rw [card_erase_of_mem dmem,palette]
  have allow {x : Plane} (xg : x∈G) (y : Plane) (yt : y∈T) : dist y x∈L := by
    obtain ⟨xe,free⟩ := mem_filter.mp xg
    obtain ⟨xs,xt⟩ := mem_sdiff.mp xe
    have ne : y≠x := fun eq=>xt (eq ▸ yt)
    exact mem_erase.mpr ⟨fun eq=>free y yt ((dist_comm _ _).trans eq),
      mem_image.mpr ⟨(y,x),mem_offDiag.mpr ⟨sub yt,xs,ne⟩,rfl⟩⟩
  have noncentral (x : Plane) (xg : x∈G) : x≠O := by
    intro eq
    have rad (z : Plane) (hz : z∈T) : dist x z=R := by rw [eq,circle z hz]
    have live : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨z,hz⟩ := live
    have rUsed : R∈L := by
      have h := allow xg z hz
      rw [dist_comm z x,rad z hz] at h
      exact h
    have old : R∈spectrum T := same.symm ▸ (mem_erase.mp rUsed).2
    obtain ⟨⟨p,q⟩,edge,len⟩ := mem_image.mp old
    obtain ⟨pt,qt,diff⟩ := mem_offDiag.mp edge
    change dist p q=R at len
    have lower := nonantipodal_quotient_multiplicity (S:=T) (T:=T) Subset.rfl pos circle pt qt diff
      (by rw [len];linarith)
    change 2*T.card≤(units T O / units T O).card+pairMultiplicity T (dist p q) at lower
    rw [cardT,period,len] at lower
    have full : T.filter (fun p=>dist x p=R)=T := by
      ext p
      simp only [mem_filter]
      exact ⟨And.left,fun hp=>⟨hp,rad p hp⟩⟩
    have xe : x∈E := (mem_filter.mp xg).1
    have row := single_le_sum (fun w (_ : w∈E)=>Nat.zero_le (T.filter (fun p=>dist w p=R)).card) xe
    rw [full,cardT] at row
    have total := matching_extension_rows S T sub pos
    change pairMultiplicity T R+(∑w∈E,(T.filter (fun p=>dist w p=R)).card)≤pairMultiplicity S R at total
    have high := cap R rUsed
    omega
  obtain ⟨x,hx,y,hy,diff⟩ := one_lt_card.mp (show 1<G.card by omega)
  apply diff
  apply odd_grid_observer_unique (n:=13) (by decide) (chart.symm O) b hb T grid
    (by rw [cardT];decide) L (by omega) (by omega)
    (fun d hd=>Erdos132.CollinearRare.realized_pos (mem_erase.mp hd).2) x y
    (by simpa using noncentral x hx) (by simpa using noncentral y hy)
  · exact allow hx
  · exact allow hy

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.five_diameter_nonantipodal
