import CircleDifferenceRows
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Erdos132.CircleDifferences
open Finset
open scoped Classical
variable {G : Type*} [AddCommGroup G]

private theorem ratio_present {B : Finset G} {x y : G} (hx : x ∈ B) (hy : y ∈ B) :
    x-y ∈ diffs B := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem killed_by_card (B : Finset G) (small : 2*(diffs B).card < 3*B.card)
    {g : G} (hg : g ∈ diffs B) : (diffs B).card • g = 0 := by
  classical
  obtain ⟨H,hset⟩ := subgroup_of_small B small
  let equiv : ↥H ≃ ↥(diffs B) := Equiv.setCongr hset
  letI : Fintype H := Fintype.ofEquiv ↥(diffs B) equiv.symm
  have size : Fintype.card H = (diffs B).card :=
    (Fintype.card_congr equiv).trans (Fintype.card_coe _)
  have mem : g ∈ H := by
    change g ∈ (H : Set G)
    rw [hset]
    exact hg
  let z : H := ⟨g,mem⟩
  have killed : Fintype.card H • z = 0 := card_nsmul_eq_zero
  have lift := congrArg (fun x : H => (x : G)) killed
  change Fintype.card H • g = 0 at lift
  rwa [size] at lift

noncomputable def angular (B : Finset ℂˣ) : Finset (Additive ℂˣ) :=
  B.map Additive.ofMul.toEmbedding

noncomputable def ratioCount (B : Finset ℂˣ) : ℕ := (diffs (angular B)).card

theorem quotient_is_root (B : Finset ℂˣ) (small : 2 * ratioCount B < 3 * B.card)
    {a b : ℂˣ} (ha : a ∈ B) (hb : b ∈ B) : a/b ∈ rootsOfUnity (ratioCount B) ℂ := by
  classical
  have angularCard : (angular B).card = B.card := card_map _
  have bound : 2*(diffs (angular B)).card < 3*(angular B).card := by
    rw [angularCard]
    exact small
  have xa : Additive.ofMul a ∈ angular B := mem_map.mpr ⟨a,ha,rfl⟩
  have xb : Additive.ofMul b ∈ angular B := mem_map.mpr ⟨b,hb,rfl⟩
  have killed := killed_by_card (angular B) bound (ratio_present xa xb)
  exact (mem_rootsOfUnity _ _).mpr (congrArg Additive.toMul killed)

/-- The observed complex sites lie in an actual multiplicative translate of
all h-th roots, with exactly h available sites and h−|B| omissions. -/
theorem regular_host (B : Finset ℂˣ) (small : 2 * ratioCount B < 3 * B.card)
    (anchor : ℂˣ) (present : anchor ∈ B) :
    ∃ C : Finset ℂˣ, B ⊆ C ∧ C.card = ratioCount B ∧
      (C \ B).card = ratioCount B - B.card ∧
      ∀ z : ℂˣ, z ∈ C ↔ z / anchor ∈ rootsOfUnity (ratioCount B) ℂ := by
  classical
  let h := ratioCount B
  have a : Additive.ofMul anchor ∈ angular B := mem_map.mpr ⟨anchor,present,rfl⟩
  have nonempty : (diffs (angular B)).Nonempty := ⟨_,ratio_present a a⟩
  letI : NeZero h := ⟨(card_pos.mpr nonempty).ne'⟩
  letI : Fintype (rootsOfUnity h ℂ) := Fintype.ofFinite _
  let C : Finset ℂˣ := univ.image (fun u : rootsOfUnity h ℂ => (u : ℂˣ) * anchor)
  have lookup (z : ℂˣ) : z ∈ C ↔ z/anchor ∈ rootsOfUnity h ℂ := by
    constructor
    · intro found
      obtain ⟨u,_,rfl⟩ := mem_image.mp found
      simpa using u.property
    · intro hz
      exact mem_image.mpr ⟨⟨z/anchor,hz⟩,mem_univ _,div_mul_cancel _ _⟩
  have sub : B ⊆ C := fun z hz => (lookup z).mpr (quotient_is_root B small hz present)
  have injective : Function.Injective (fun u : rootsOfUnity h ℂ => (u : ℂˣ) * anchor) :=
    fun _ _ eq => Subtype.ext (mul_right_cancel eq)
  have size : C.card = h := by
    change (univ.image (fun u : rootsOfUnity h ℂ => (u : ℂˣ) * anchor)).card = h
    rw [card_image_of_injective _ injective,card_univ,← Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]
  refine ⟨C,sub,size,?_,lookup⟩
  rw [card_sdiff_of_subset sub,size]

end Erdos132.CircleDifferences
#print axioms Erdos132.CircleDifferences.killed_by_card
#print axioms Erdos132.CircleDifferences.quotient_is_root
#print axioms Erdos132.CircleDifferences.regular_host
