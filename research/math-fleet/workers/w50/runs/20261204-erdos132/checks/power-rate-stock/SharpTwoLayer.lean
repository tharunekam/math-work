import TwoRareCutoff
import OMAReductions.R_erdos_132_R2_H1_R1

/-! Transfer the sharp planar rank-one multiplicity estimate across the
isometry used in Factory's proof, then retain the two outer convex layers. -/

noncomputable section
namespace Erdos132W50.Cutoff
open Erdos132 Erdos132.New Finset
open scoped Classical

private theorem rank_one_complex (bound : OMA.R_erdos_132_R2_H1_R1.H1)
    (S : Finset ℂ) (d : ℝ) (positive : 0 < d)
    (rank : ((S.offDiag.image (fun p => dist p.1 p.2)).filter (fun r => d < r)).card ≤ 1) :
    2 * mult S d ≤ 3 * S.card := by
  obtain ⟨A, rfl⟩ := TwoBridge.exists_eq_toComplex S
  have sub : (A.offDiag.image (fun p => dist p.1 p.2)).filter (fun r => d < r) ⊆
      ((TwoBridge.toComplex A).offDiag.image (fun p => dist p.1 p.2)).filter (fun r => d < r) := by
    intro r hr
    obtain ⟨hrA, hgt⟩ := mem_filter.mp hr
    obtain ⟨⟨x,y⟩, hxy, rfl⟩ := mem_image.mp hrA
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hxy
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(TwoBridge.toC x, TwoBridge.toC y), ?_, ?_⟩, hgt⟩
    · exact mem_offDiag.mpr ⟨TwoBridge.mem_toComplex.mpr ⟨x,hx,rfl⟩,
        TwoBridge.mem_toComplex.mpr ⟨y,hy,rfl⟩, fun h => ne (TwoBridge.toC.injective h)⟩
    · exact TwoBridge.dist_toC x y
  have cap := bound A d positive ((card_le_card sub).trans rank)
  rwa [TwoBridge.pairMultiplicity_eq_mult A positive.ne', ← TwoBridge.card_toComplex A] at cap

/-- If the two largest distances do not both qualify, one of the first
two convex layers contains more than one third of the original sites. -/
theorem dense_outer_layer (bound : OMA.R_erdos_132_R2_H1_R1.H1)
    (X : Finset ℂ) (two : 2 ≤ (distances X).card) (few : (rare X).card < 2) :
    ∃ i < 2, X.card < 3 * (layer (peel X i)).card := by
  classical
  by_contra! small
  let S := X \ peel X 2
  have layers := FirstStep.card_sdiff_peel_le X 2
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at layers
  have zero := small 0 (by decide)
  have one := small 1 (by decide)
  have sparse : 3 * S.card ≤ 2 * X.card := by
    dsimp only [S]
    omega
  let D := X.offDiag.image (fun p => dist p.1 p.2)
  let top := D.filter (fun d => (D.filter (fun r => d < r)).card < 2)
  have topCard : top.card = 2 := by
    apply FirstStep.topK_card
    change 2 ≤ (X.offDiag.image (fun p => dist p.1 p.2)).card
    rwa [← FirstStep.distances_eq]
  have subset : top ⊆ rare X := by
    intro d hd
    obtain ⟨memD,rank⟩ := mem_filter.mp hd
    have memDist : d ∈ distances X := by rw [FirstStep.distances_eq]; exact memD
    have pos := TwoBridge.pos_of_mem_distances memDist
    have loc {x y : ℂ} (hx : x ∈ X) (hy : y ∈ X) (eq : dist x y = d) : x ∈ S := by
      apply mem_sdiff.mpr
      refine ⟨hx,fun hp => ?_⟩
      have deeper := FirstStep.upper_rank_ge_of_mem_peel X 2 hp hy
      rw [eq] at deeper
      exact (Nat.not_lt_of_ge deeper) rank
    have pairs : X.offDiag.filter (fun p => dist p.1 p.2 = d) =
        S.offDiag.filter (fun p => dist p.1 p.2 = d) := by
      ext ⟨x,y⟩
      simp only [mem_filter, mem_offDiag]
      constructor
      · rintro ⟨⟨hx,hy,ne⟩,eq⟩
        exact ⟨⟨loc hx hy eq, loc hy hx ((dist_comm y x).trans eq), ne⟩,eq⟩
      · rintro ⟨⟨hx,hy,ne⟩,eq⟩
        exact ⟨⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1,ne⟩,eq⟩
    have ranks : (S.offDiag.image (fun p => dist p.1 p.2)).filter (fun r => d < r) ⊆
        D.filter (fun r => d < r) := by
      intro r hr
      obtain ⟨hr',gt⟩ := mem_filter.mp hr
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hr'
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hp
      exact mem_filter.mpr ⟨mem_image.mpr ⟨p,mem_offDiag.mpr
        ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1,ne⟩,rfl⟩,gt⟩
    have cap := rank_one_complex bound S d pos ((card_le_card ranks).trans (by omega))
    have equality := congrArg Finset.card pairs
    rw [FirstStep.card_offDiag_filter X pos.ne', FirstStep.card_offDiag_filter S pos.ne'] at equality
    exact mem_filter.mpr ⟨memDist,by omega⟩
  have cover := card_le_card subset
  omega

theorem complex_level_two (bound : OMA.R_erdos_132_R2_H1_R1.H1)
    (X : Finset ℂ) (size : cutoff 2 2 ≤ X.card) : 2 ≤ (rare X).card := by
  change bigN 2 (16*758^3) (96^3) + (3+2*2^2) ≤ X.card at size
  let p : Par := ⟨2,16*758^3,96^3⟩
  have ok : p.Ok := ⟨by decide, by norm_num [p], by norm_num [p]⟩
  have large : p.N₀ ≤ X.card := (Nat.le_add_right (bigN _ _ _) _).trans size
  by_contra small
  obtain ⟨i,_,layerSize⟩ := dense_outer_layer bound X (labels_of_card (by omega)) (Nat.lt_of_not_ge small)
  let Y := peel X i
  obtain ⟨j,v,l,inLayer,layerCover,chain⟩ := Chain.l103 Y
  obtain ⟨cards,_,_,counts⟩ := Chain.d5 j X
  have few : (rare X).card ≤ p.R := by
    change (rare X).card ≤ 2-1
    omega
  have situation : Sit p (rot j X) := ⟨Constants.kf p ok, Constants.sf p _ ok (cards ▸ large),
    counts ▸ few, TwoBridge.circleBound _ _, conicBound, twoCirclesBound⟩
  have sites : SeqIn (rot j X) (fun a => Complex.I ^ j * v a) l :=
    ⟨chain,fun a ha => mem_image_of_mem _ (peel_subset X i (FirstStep.mem_layer.1 (inLayer a ha)).1)⟩
  have length : X.card < 24*l := by
    have hl : X.card < 3 * (layer Y).card := layerSize
    omega
  have lengthReal : p.α * X.card < l := by
    rw [Par.α,one_div,inv_mul_lt_iff₀ (by exact_mod_cast Constants.alphaInv_pos ok.1)]
    have hl : X.card < alphaInv p.k * l := length
    exact_mod_cast hl
  obtain ⟨o,w,L,center⟩ := centre p _ situation _ l sites (cards ▸ lengthReal)
  obtain ⟨T,b,scaleData⟩ := scale p _ situation o w L center
  exact ScaleTwo.p146 p situation.K TwoBridge.lemmaO_shift o w T b scaleData

theorem two_rare_from_rank_one (bound : OMA.R_erdos_132_R2_H1_R1.H1)
    (A : Finset (EuclideanSpace ℝ (Fin 2))) (size : cutoff 2 2 ≤ A.card) :
    2 ≤ (OMA.S_erdos_132.rareDistances A).card :=
  (TwoBridge.level_statement_iff 2 (cutoff 2 2)).mp (complex_level_two bound) A size

end Erdos132W50.Cutoff
end
