import RelativeSimilarity

namespace Erdos132.RelativeSimilarityCapacity
open Finset CircleFieldTower DenseFieldMirror ReflectionPersistence BaseReflectionCapacity RelativeSimilarity
open scoped ComplexConjugate Classical

/-- Normalization carries the reflection of any bisector to the
reflection of its normalized pair. -/
theorem commutes {o v x y : ℂ} (ne : v≠o) (diff : x≠y) (z : ℂ) :
    reflectPair (normalize o v x) (normalize o v y) (normalize o v z) =
      normalize o v (reflectPair x y z) := by
  have gd (a b : ℂ) : normalize o v a-normalize o v b=(a-b)/(v-o) := by
    unfold normalize
    ring
  have gc (a b : ℂ) : conj (normalize o v a)-conj (normalize o v b)=
      (conj a-conj b)/(conj v-conj o) := by
    calc
      _=conj (normalize o v a-normalize o v b) := (map_sub (starRingEnd ℂ) _ _).symm
      _=_ := by rw [gd,map_div,map_sub,map_sub]
  have nv : v-o≠0 := sub_ne_zero.mpr ne
  have cv : conj v-conj o≠0 := sub_ne_zero.mpr (fun e => ne ((starRingEnd ℂ).injective e))
  have cy : conj y-conj x≠0 := sub_ne_zero.mpr (fun e => diff.symm ((starRingEnd ℂ).injective e))
  simp only [reflectPair,gd,gc]
  unfold normalize
  field_simp [nv,cv,cy] <;> ring

private theorem involutive {x y : ℂ} (diff : x≠y) : Function.Involutive (reflectPair x y) := by
  obtain ⟨a,b,rep,inv⟩ := ReflectionPersistence.explicit x y diff
  rwa [funext rep]

theorem representatives (B : Finset ℂ) {o v x y : ℂ} (ne : v≠o) (diff : x≠y) :
    (side (sites o v B) (reflectPair (normalize o v x) (normalize o v y))).card =
      (side B (reflectPair x y)).card := by
  let f := normalize o v
  let r := reflectPair x y
  let g := reflectPair (f x) (f y)
  have inj : Function.Injective f := RelativeSimilarity.injective ne
  have eq (z : ℂ) : g (f z)=f (r z) := commutes ne diff z
  have identical : moved (sites o v B) g = (moved B r).image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨zb,gb,dz⟩ := mem_filter.mp hz
      obtain ⟨a,ab,rfl⟩ := mem_image.mp zb
      obtain ⟨b,bb,eb⟩ := mem_image.mp gb
      have rb : r a=b := inj ((eq a).symm.trans eb.symm)
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ab,rb.symm ▸ bb,
        fun same => dz ((eq a).trans (congrArg f same))⟩,rfl⟩
    · intro hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      obtain ⟨ab,rb,diffA⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_image_of_mem _ ab,?_,?_⟩
      · rw [eq]
        exact mem_image_of_mem _ rb
      · intro same
        exact diffA (inj ((eq a).symm.trans same))
  have left := twice (sites o v B) g (involutive (fun e => diff (inj e)))
  have right := twice B r (involutive diff)
  rw [identical,card_image_of_injective _ inj] at left
  change (side (sites o v B) g).card=(side B r).card
  omega

theorem capacity_eq (B : Finset ℂ) {o v : ℂ} (ne : v≠o) :
    capacity (sites o v B)=capacity B := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨x,y⟩ hm
    obtain ⟨xb,yb,diff⟩ := mem_offDiag.mp hm
    obtain ⟨a,ha,rfl⟩ := mem_image.mp xb
    obtain ⟨b,hb,rfl⟩ := mem_image.mp yb
    have neab : a≠b := fun e => diff (congrArg _ e)
    exact (representatives B ne neab).le.trans
      (Finset.le_sup (show (a,b)∈B.offDiag from mem_offDiag.mpr ⟨ha,hb,neab⟩))
  · apply Finset.sup_le
    rintro ⟨a,b⟩ hm
    obtain ⟨ab,bb,diff⟩ := mem_offDiag.mp hm
    let f := normalize o v
    have pair : (f a,f b)∈(sites o v B).offDiag := mem_offDiag.mpr
      ⟨mem_image_of_mem _ ab,mem_image_of_mem _ bb,fun e => diff (RelativeSimilarity.injective ne e)⟩
    exact (representatives B ne diff).symm.le.trans (Finset.le_sup pair)

/-- Arbitrary-origin sharp lower bounds from intrinsic squared-distance
rank, with the finite capacity computed on the original sites. -/
theorem arbitrary_base (B A : Finset ℂ) (sub : B⊆A) (two : 2≤B.card) (r : ℕ) :
    (((2*r : ℕ) : Cardinal) ≤ IntrinsicRelativeRank.rank B A →
      (spectrum B).card+r*B.card+RelativeMirrorBudget.triangular r ≤ (spectrum A).card) ∧
    (((2*r+1 : ℕ) : Cardinal) ≤ IntrinsicRelativeRank.rank B A →
      (spectrum B).card+(r+1)*B.card+RelativeMirrorBudget.triangular (r+1) ≤
        (spectrum A).card+capacity B) := by
  obtain ⟨o,ob,v,vb,diff⟩ := one_lt_card.mp (show 1<B.card by omega)
  simpa only [capacity_eq B diff.symm] using RelativeSimilarity.arbitrary B A sub ob vb diff.symm r

end Erdos132.RelativeSimilarityCapacity
#print axioms Erdos132.RelativeSimilarityCapacity.commutes
#print axioms Erdos132.RelativeSimilarityCapacity.representatives
#print axioms Erdos132.RelativeSimilarityCapacity.capacity_eq
#print axioms Erdos132.RelativeSimilarityCapacity.arbitrary_base
