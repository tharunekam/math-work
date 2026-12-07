import CircleCosineTranslations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

namespace Erdos132.CircleSignedGrid
open Finset
open scoped Classical

noncomputable def differences (U : Finset ℝ) := (U×ˢU).image (fun p => p.1-p.2)
noncomputable def chordCosines (U : Finset ℝ) :=
  U.offDiag.image (fun p => Real.cos (p.1-p.2))
private noncomputable def lifts (c : ℝ) : Finset ℝ :=
  {Real.arccos c,-Real.arccos c,2*Real.pi-Real.arccos c,Real.arccos c-2*Real.pi}

private theorem four_lifts (t : ℝ) (low : -(2*Real.pi)≤t) (high : t≤2*Real.pi) :
    t∈lifts (Real.cos t) := by
  classical
  have pp := Real.pi_pos
  simp only [lifts,mem_insert,mem_singleton]
  by_cases nonnegative : 0≤t
  · by_cases first : t≤Real.pi
    · exact Or.inl (Real.arccos_cos nonnegative first).symm
    · have hf := Real.arccos_cos (x:=2*Real.pi-t) (by linarith) (by linarith)
      rw [Real.cos_two_pi_sub] at hf
      exact Or.inr (Or.inr (Or.inl (by linarith)))
  · by_cases second : -t≤Real.pi
    · have hf := Real.arccos_cos (x:=-t) (by linarith) second
      rw [Real.cos_neg] at hf
      exact Or.inr (Or.inl (by linarith))
    · have hf := Real.arccos_cos (x:=2*Real.pi-(-t)) (by linarith) (by linarith)
      rw [Real.cos_two_pi_sub,Real.cos_neg] at hf
      exact Or.inr (Or.inr (Or.inr (by linarith)))

private theorem lifts_card (c : ℝ) : (lifts c).card≤4 := by
  classical
  unfold lifts
  exact card_le_four

/-- The real differences of a directional lift of a circle use at most four
values per realized cosine and one value for its diagonal. -/
theorem differences_card (U : Finset ℝ) (bounds : ∀u∈U,0≤u ∧ u≤2*Real.pi) :
    (differences U).card≤4*(chordCosines U).card+1 := by
  classical
  let D := chordCosines U
  have sub : differences U ⊆ insert 0 (D.biUnion lifts) := by
    intro t ht
    obtain ⟨⟨x,y⟩,member,eq⟩ := mem_image.mp ht
    obtain ⟨hx,hy⟩ := mem_product.mp member
    change x-y=t at eq
    by_cases same : x=y
    · have zero : t=0 := by linarith
      exact mem_insert.mpr (Or.inl zero)
    · obtain ⟨xl,xh⟩ := bounds x hx
      obtain ⟨yl,yh⟩ := bounds y hy
      have realiz : Real.cos t∈D :=
        mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨hx,hy,same⟩,congrArg Real.cos eq⟩
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨Real.cos t,realiz,four_lifts t (by linarith) (by linarith)⟩)
  have q : (D.biUnion lifts).card≤4*D.card := calc
    _ ≤ ∑c∈D,(lifts c).card := by apply card_biUnion_le
    _ ≤ ∑_c∈D,4 := sum_le_sum (fun c _ => lifts_card c)
    _ = _ := by simp [Nat.mul_comm]
  have outside := (card_le_card sub).trans (card_insert_le _ _)
  change (differences U).card≤4*D.card+1
  omega

/-- Independent negative translates of each signed core lie in the
corresponding difference set. Thus this single sign class requires only
the count D of available internal chord cosines. -/
theorem signed_cosine_grid (a b : ℝ) (bp : 0<b) (distinct : a≠0 ∨ b≠1)
    (U V : Finset ℝ) (D : ℕ) (du : (chordCosines U).card≤D) (dv : (chordCosines V).card≤D)
    (inU : ∀u∈U,0≤u ∧ u≤2*Real.pi) (inV : ∀v∈V,0≤v ∧ v≤2*Real.pi)
    (g : ℕ) (x y : ℕ→ℝ)
    (xb : ∀i≤g,x i∈Set.Icc (0:ℝ) Real.pi) (yb : ∀i≤g,y i∈Set.Icc (0:ℝ) Real.pi)
    (xs : StrictMonoOn x (Set.Iic g)) (ys : StrictMonoOn y (Set.Iic g))
    (law : ∀i≤g,Real.cos (y i)=a+b*Real.cos (x i))
    (xU : ∀i≤g,x i∈U) (yV : ∀i≤g,y i∈V) :
    g^3*(U.card*V.card)≤100*(4*D+1)^4 := by
  classical
  let neg (W : Finset ℝ) := W.image (fun z => -z)
  have negCard (W : Finset ℝ) : (neg W).card=W.card :=
    card_image_of_injective _ (fun _ _ h => neg_inj.mp h)
  have cover (W : Finset ℝ) (z w : ℝ) (hz : z∈W) (hw : w∈neg W) :
      z+w∈differences W := by
    obtain ⟨v,hv,eq⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(z,v),mem_product.mpr ⟨hz,hv⟩,by change z-v=z+w; linarith⟩
  have wU := differences_card U inU
  have wV := differences_card V inV
  have total := cosine_translates a b bp distinct (neg U) (neg V) (differences U) (differences V)
    (g:=g) (M:=4*D+1) x y (by omega) (by omega) xb yb xs ys law
    (fun i hi w hw => cover U _ _ (xU i hi) hw) (fun i hi w hw => cover V _ _ (yV i hi) hw)
  rwa [negCard,negCard] at total

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.differences_card
#print axioms Erdos132.CircleSignedGrid.signed_cosine_grid
