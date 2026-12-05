import RotationRadialPalettes

namespace Erdos132.RotationRadialPalettes

open Finset
open Erdos132.GenericRotationSpectrum (signatures)
open scoped Classical

private theorem swap_value (x y : ℝ) : sumProduct (y,x)=sumProduct (x,y) := by
  unfold sumProduct
  rw [add_comm y x,mul_comm y x]

/-- The unordered palette of two finite sets of radii has precisely one duplicate
for each strict pair of common levels. The identity uses ordinary real levels
and makes no positivity or disjointness assumption. -/
theorem palette_card_exact (P Q : Finset ℝ) :
    ((P ×ˢ Q).image sumProduct).card + (P ∩ Q).card.choose 2 = P.card*Q.card := by
  classical
  let I := P ∩ Q
  let T := P ×ˢ Q
  let D := (I ×ˢ I).filter (fun p => p.1<p.2)
  let U := T \ D
  have sub : D ⊆ T := by
    intro p hp
    obtain ⟨l,r⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨(mem_inter.mp l).1,(mem_inter.mp r).2⟩
  have inj : Set.InjOn sumProduct (U : Set (ℝ × ℝ)) := by
    rintro ⟨a,b⟩ ab ⟨c,d⟩ cd eq
    rcases sum_product_fiber eq with same|swapped
    · exact same
    · have h1 : a=d := congrArg Prod.fst swapped
      have h2 : b=c := congrArg Prod.snd swapped
      subst d
      subst c
      obtain ⟨source,keep⟩ := mem_sdiff.mp ab
      obtain ⟨reverse,stay⟩ := mem_sdiff.mp cd
      obtain ⟨aP,bQ⟩ := mem_product.mp source
      obtain ⟨bP,aQ⟩ := mem_product.mp reverse
      have aI : a∈I := mem_inter.mpr ⟨aP,aQ⟩
      have bI : b∈I := mem_inter.mpr ⟨bP,bQ⟩
      rcases lt_trichotomy a b with less|same|greater
      · exact (keep (mem_filter.mpr ⟨mem_product.mpr ⟨aI,bI⟩,less⟩)).elim
      · subst b
        rfl
      · exact (stay (mem_filter.mpr ⟨mem_product.mpr ⟨bI,aI⟩,greater⟩)).elim
  have cover : T.image sumProduct ⊆ U.image sumProduct := by
    intro v hv
    obtain ⟨⟨a,b⟩,pair,rfl⟩ := mem_image.mp hv
    by_cases drop : (a,b)∈D
    · obtain ⟨both,less⟩ := mem_filter.mp drop
      obtain ⟨aI,bI⟩ := mem_product.mp both
      have flipped : (b,a)∈T := mem_product.mpr ⟨(mem_inter.mp bI).1,(mem_inter.mp aI).2⟩
      have keep : (b,a)∉D := fun fail => (not_lt_of_ge (le_of_lt less)) (mem_filter.mp fail).2
      exact mem_image.mpr ⟨(b,a),mem_sdiff.mpr ⟨flipped,keep⟩,swap_value a b⟩
    · exact mem_image_of_mem sumProduct (mem_sdiff.mpr ⟨pair,drop⟩)
  have images : T.image sumProduct=U.image sumProduct :=
    Subset.antisymm cover (image_subset_image (show U ⊆ T from sdiff_subset))
  have removed : D.card=I.card.choose 2 := card_product_filter_lt (s:=I)
  have partition := card_sdiff_add_card_eq_card sub
  change U.card+D.card=T.card at partition
  change (T.image sumProduct).card+I.card.choose 2=P.card*Q.card
  rw [images,card_image_of_injOn inj,← removed,partition]
  exact card_product _ _

theorem overlap_bound (A B : Finset ℂ) :
    (levels A).card*(levels B).card-((levels A) ∩ (levels B)).card.choose 2 ≤
      (signatures A B).card := by
  have count := palette_card_exact (levels A) (levels B)
  have lower := radial_card A B
  omega

end Erdos132.RotationRadialPalettes

#print axioms Erdos132.RotationRadialPalettes.palette_card_exact
#print axioms Erdos132.RotationRadialPalettes.overlap_bound
