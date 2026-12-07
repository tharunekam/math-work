import AmbientIntrinsicCharge
import RelativeSimilarity
import RareSimilarity

namespace Erdos132.AmbientSimilarityCharge
open Finset IntermediateField RelativeSimilarity IntrinsicRelativeRank
open CircleFieldStep CircleFieldTower RelativeFieldGrowth
open ConstructibleRare (chart planar)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical ComplexConjugate

theorem normalize_rare {o v : ℂ} (ne : v≠o) (A : Finset ℂ) :
    (rareDistances (planar (sites o v A))).card=(rareDistances (planar A)).card := by
  classical
  let f : EuclideanSpace ℝ (Fin 2) ↪ EuclideanSpace ℝ (Fin 2) :=
    ⟨fun x => chart (normalize o v (chart.symm x)), fun _ _ h =>
      chart.symm.injective (RelativeSimilarity.injective ne (chart.injective h))⟩
  have eq : (planar A).map f = planar (sites o v A) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨normalize o v z,mem_image_of_mem _ hz,by simp [f]⟩
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact mem_map.mpr ⟨chart z,mem_map.mpr ⟨z,hz,rfl⟩,by simp [f]⟩
  rw [← eq]
  apply RareSimilarity.rare_card _ f (‖v-o‖⁻¹) (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))
  intro x hx y hy
  change dist (chart (normalize o v (chart.symm x))) (chart (normalize o v (chart.symm y))) =
    ‖v-o‖⁻¹*dist x y
  rw [chart.dist_map, ← chart.symm.dist_map x y, dist_eq_norm, dist_eq_norm]
  have dif (u w : ℂ) : normalize o v u-normalize o v w=(u-w)/(v-o) := by unfold normalize; ring
  rw [dif,norm_div,div_eq_mul_inv,mul_comm]

/-- Intrinsic form with no chosen points, field-tower hypotheses or
auxiliary cardinalities. R counts the actual Euclidean rare distances. -/
theorem bound (B A : Finset ℂ) (sub : B⊆A) (two : 2≤B.card) (d q : ℕ)
    (count : A.card=q+1) (dimension : (d : Cardinal) ≤ rank B A) :
    B.card*(B.card-1)+q*B.card*d ≤ A.card*q+2*q*(rareDistances (planar A)).card := by
  classical
  obtain ⟨o,ob,v,vb,diff⟩ := one_lt_card.mp (show 1<B.card by omega)
  have ne : v≠o := diff.symm
  let G := metricField B
  let F := (algebraicClosure G ℂ).restrictScalars ℚ
  let B' := sites o v B
  let A' := sites o v A
  obtain ⟨cl,st,stored⟩ := IntrinsicRelativeRank.closure_data B
  have k : value v o∈F := stored _ (mem_image.mpr ⟨(v,o),mem_offDiag.mpr ⟨vb,ob,ne⟩,rfl⟩)
  have zB : 0∈B' := by
    have tmp := mem_image_of_mem (normalize o v) ob
    simpa [B',sites,normalize] using tmp
  have uB : 1∈B' := by
    have tmp := mem_image_of_mem (normalize o v) vb
    simpa [B',sites,normalize,sub_ne_zero.mpr ne] using tmp
  have db (d : ℂ) (hd : d∈spectrum B') : d∈F := by
    have big : d*value v o∈spectrum B := (labels ne B) ▸ mem_image_of_mem (fun q => q*value v o) hd
    have rec : d = (d*value v o)/(value v o) := (eq_div_iff (scale_ne ne)).mpr rfl
    rw [rec]
    exact F.div_mem (stored _ big) k
  have coord (z : ℂ) (hz : z∈B') : z∈F :=
    mem_closed cl (quadratic_algebraic (RelativeSquaredDistanceField.all_coordinates B' F zB uB db z hz).1)
  have size : B'.card=B.card := card_image_of_injective _ (injective ne)
  have large : 2≤B'.card := by
    have many := one_lt_card.mpr (show ∃ x∈B',∃ y∈B',x≠y from ⟨0,zB,1,uB,zero_ne_one⟩)
    omega
  have sets : B'⊆A' := image_subset_image sub
  have rk : rank B A ≤ (AlgebraicIndependent.matroid F ℂ).cRk (spectrum A' : Set ℂ) :=
    (rank_le_closure G _).trans (chart_rank ne k A)
  have nA : A'.card=A.card := card_image_of_injective _ (RelativeSimilarity.injective ne)
  have R := AmbientIntrinsicCharge.retained F B' A' cl st sets large coord d q
    (nA.trans count) (dimension.trans rk)
  have rareEq : (rareDistances (planar A')).card=(rareDistances (planar A)).card := normalize_rare ne A
  simpa only [size,nA,rareEq] using R

end Erdos132.AmbientSimilarityCharge
#print axioms Erdos132.AmbientSimilarityCharge.normalize_rare
#print axioms Erdos132.AmbientSimilarityCharge.bound
