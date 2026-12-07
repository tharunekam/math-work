import IntrinsicRelativeRank

namespace Erdos132.RelativeSimilarity
open Finset CircleFieldStep CircleFieldTower IntrinsicRelativeRank RelativeFieldGrowth
open scoped ComplexConjugate Classical

noncomputable def normalize (o v z : ℂ) : ℂ := (z-o)/(v-o)
noncomputable def sites (o v : ℂ) (B : Finset ℂ) := B.image (normalize o v)

theorem injective {o v : ℂ} (ne : v≠o) : Function.Injective (normalize o v) := by
  intro x y eq
  have q := congrArg (fun z : ℂ => z*(v-o)) eq
  simpa [normalize,div_mul_cancel₀ _ (sub_ne_zero.mpr ne)] using q

theorem scales {o v : ℂ} (ne : v≠o) (x y : ℂ) :
    value (normalize o v x) (normalize o v y) * value v o = value x y := by
  have q : v-o ≠ 0 := sub_ne_zero.mpr ne
  have b : conj v-conj o ≠ 0 := sub_ne_zero.mpr (fun e => ne ((starRingEnd ℂ).injective e))
  simp only [RelativeSquaredDistanceField.square,normalize,map_div,map_sub]
  field_simp [q,b] <;> ring

theorem scale_ne {o v : ℂ} (ne : v≠o) : value v o ≠ 0 := by
  rw [RelativeSquaredDistanceField.square]
  exact mul_ne_zero (sub_ne_zero.mpr ne)
    (sub_ne_zero.mpr (fun e => ne ((starRingEnd ℂ).injective e)))

/-- The original spectrum is obtained by multiplying the normalized
one by precisely the old base squared distance. -/
theorem labels {o v : ℂ} (ne : v≠o) (B : Finset ℂ) :
    (spectrum (sites o v B)).image (fun d => d * value v o) = spectrum B := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
    obtain ⟨⟨x,y⟩,pair,rfl⟩ := mem_image.mp hw
    obtain ⟨xb,yb,diff⟩ := mem_offDiag.mp pair
    obtain ⟨a,ha,rfl⟩ := mem_image.mp xb
    obtain ⟨b,hb,rfl⟩ := mem_image.mp yb
    exact mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,fun e => diff (congrArg _ e)⟩,
      (scales ne a b).symm⟩
  · intro hd
    obtain ⟨⟨x,y⟩,pair,rfl⟩ := mem_image.mp hd
    obtain ⟨xb,yb,apart⟩ := mem_offDiag.mp pair
    refine mem_image.mpr ⟨_,mem_image.mpr ⟨(normalize o v x, normalize o v y),
      mem_offDiag.mpr ⟨mem_image_of_mem _ xb,mem_image_of_mem _ yb,fun e => apart (injective ne e)⟩,
      rfl⟩,scales ne x y⟩

theorem card_labels {o v : ℂ} (ne : v≠o) (B : Finset ℂ) :
    (spectrum (sites o v B)).card = (spectrum B).card := by
  have inj : Function.Injective (fun d : ℂ => d*value v o) := fun _ _ e => mul_right_cancel₀ (scale_ne ne) e
  rw [← labels ne B,card_image_of_injective _ inj]

theorem chart_rank {F : IntermediateField ℚ ℂ} {o v : ℂ} (ne : v≠o) (factor : value v o ∈ F)
    (A : Finset ℂ) :
    (AlgebraicIndependent.matroid F ℂ).cRk (spectrum A : Set ℂ) ≤
      (AlgebraicIndependent.matroid F ℂ).cRk (spectrum (sites o v A) : Set ℂ) := by
  let N := AlgebraicIndependent.matroid F ℂ
  let X : Set ℂ := spectrum (sites o v A)
  have sub : (spectrum A : Set ℂ) ⊆ N.closure X := by
    intro d hd
    have old : d ∈ (spectrum (sites o v A)).image (fun q => q*value v o) := (labels ne A).symm ▸ hd
    obtain ⟨q,hq,rfl⟩ := mem_image.mp old
    rw [show N=AlgebraicIndependent.matroid F ℂ from rfl,AlgebraicIndependent.matroid_closure_eq]
    let S := Algebra.adjoin F X
    have member : q*value v o ∈ S := S.mul_mem (Algebra.subset_adjoin hq)
      (S.algebraMap_mem (⟨value v o,factor⟩ : F))
    exact isAlgebraic_algebraMap (A:=ℂ) (⟨_,member⟩ : S)
  exact (N.cRk_le_of_subset sub).trans (N.cRk_closure X).le

/-- The actual distance-palette rank of an arbitrary finite planar
extension gives the two sharp inequalities. The two chosen distinct
sites set the Euclidean coordinate chart. -/
theorem arbitrary (B A : Finset ℂ) (sub : B⊆A) {o v : ℂ} (ob : o∈B) (vb : v∈B)
    (ne : v≠o) (r : ℕ) :
    (((2*r : ℕ) : Cardinal) ≤ rank B A →
      (spectrum B).card+r*B.card+RelativeMirrorBudget.triangular r ≤ (spectrum A).card) ∧
    (((2*r+1 : ℕ) : Cardinal) ≤ rank B A →
      (spectrum B).card+(r+1)*B.card+RelativeMirrorBudget.triangular (r+1) ≤
        (spectrum A).card+BaseReflectionCapacity.capacity (sites o v B)) := by
  classical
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
  have result := IntrinsicRelativeRank.retained F B' A' cl st sets large coord r
  have rk : rank B A ≤ (AlgebraicIndependent.matroid F ℂ).cRk (spectrum A' : Set ℂ) :=
    (rank_le_closure G _).trans (chart_rank ne k A)
  have da : (spectrum A').card=(spectrum A).card := card_labels ne A
  have ds : (spectrum B').card=(spectrum B).card := card_labels ne B
  rw [da,ds,size] at result
  exact ⟨fun hr => result.1 (hr.trans rk),fun hr => result.2 (hr.trans rk)⟩

end Erdos132.RelativeSimilarity
#print axioms Erdos132.RelativeSimilarity.injective
#print axioms Erdos132.RelativeSimilarity.scales
#print axioms Erdos132.RelativeSimilarity.labels
#print axioms Erdos132.RelativeSimilarity.card_labels
#print axioms Erdos132.RelativeSimilarity.chart_rank
#print axioms Erdos132.RelativeSimilarity.arbitrary
