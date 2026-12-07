import QuadAnchors
import OMAStatements.S_erdos_132

namespace Erdos132.QuadraticPalette
open Finset Erdos132.PlanarGram
open OMA.S_erdos_132 (pairMultiplicity)

def PointwiseBound (d : K) : Prop :=
  ∀ A : Finset Plane, HasPalette A →
    (A.offDiag.filter (fun e => scaled e.1 e.2=ev d)).card≤2*A.card

private theorem dilation (c : ℝ) (x y : Plane) :
    scaled (c • x) (c • y)=c^2*scaled x y := by
  simp only [scaled,sqDist,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem scaled_bound_with (A : Finset Plane) (d : K) (bound : PointwiseBound d)
    (c r : ℝ) (cp : 0<c) (square : c^2*(2*r^2)=ev d)
    (realizes : ∀ x∈A, ∀ y∈A, x≠y →
      ∃ t∈palette, c^2*scaled x y=ev t) :
    (A.offDiag.filter (fun e => dist e.1 e.2=r)).card≤2*A.card := by
  classical
  let f (x : Plane) := c • x
  let S := A.image f
  have inj : Function.Injective f := by
    intro x y eq
    have h := congrArg (fun v : Plane => c⁻¹ • v) eq
    simpa [f,smul_smul,cp.ne'] using h
  have pal : HasPalette S := by
    intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨t,ht,eq⟩ := realizes u hu v hv (fun e => ne (congrArg f e))
    exact ⟨t,ht,(dilation c u v).trans eq⟩
  have sz : S.card=A.card := card_image_of_injective _ inj
  rw [←sz]
  apply le_trans _ (bound S pal)
  apply card_le_card_of_injOn (fun e : Plane×Plane => (f e.1,f e.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨ha,eq⟩ := mem_filter.mp h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp ha
    refine mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,fun e => ne (inj e)⟩,?_⟩
    change scaled (c • x) (c • y)=ev d
    rw [dilation,scaled,sqDist,eq,square]
  · intro p _ q _ h
    exact Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))

/-- Colours in different valuation cells may have arbitrary additional
lengths. Only cells containing the target edges require the five-value
normalized internal spectrum for the counting argument. -/
theorem partitioned_with {ι : Type*} (A : Finset Plane) (region : Plane→ι)
    (d : K) (bound : PointwiseBound d) (c r : ℝ) (cp : 0<c)
    (square : c^2*(2*r^2)=ev d)
    (same : ∀ x∈A, ∀ y∈A, dist x y=r → region x=region y)
    (realizes : ∀ x∈A, ∀ y∈A, x≠y → region x=region y →
      ∃ t∈palette, c^2*scaled x y=ev t) :
    pairMultiplicity A r ≤ A.card := by
  classical
  let C (j : ι) := A.filter (fun x => region x=j)
  let I := A.image region
  let E := A.offDiag.filter (fun e => dist e.1 e.2=r)
  have per (j : ι) : (E.filter (fun e => region e.1=j)).card≤2*(C j).card := by
    apply le_trans _ (scaled_bound_with (C j) d bound c r cp square ?_)
    · apply card_le_card
      rintro ⟨x,y⟩ h
      obtain ⟨he,hxj⟩ := mem_filter.mp h
      obtain ⟨ho,eq⟩ := mem_filter.mp he
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp ho
      have hyj := (same x hx y hy eq).symm.trans hxj
      exact mem_filter.mpr ⟨mem_offDiag.mpr
        ⟨mem_filter.mpr ⟨hx,hxj⟩,mem_filter.mpr ⟨hy,hyj⟩,ne⟩,eq⟩
    · intro x hx y hy ne
      obtain ⟨xa,xj⟩ := mem_filter.mp hx
      obtain ⟨ya,yj⟩ := mem_filter.mp hy
      exact realizes x xa y ya ne (xj.trans yj.symm)
  have parts : A.card=∑ j∈I,(C j).card := card_eq_sum_card_image region A
  apply Nat.div_le_of_le_mul
  change E.card≤2*A.card
  calc E.card=∑ j∈I,(E.filter (fun e => region e.1=j)).card :=
          card_eq_sum_card_fiberwise (fun e he => mem_image_of_mem region
            (mem_offDiag.mp (mem_filter.mp he).1).1)
       _ ≤ ∑ j∈I,2*(C j).card := sum_le_sum (fun j _ => per j)
       _ = 2*A.card := by rw [←mul_sum,←parts]

#print axioms scaled_bound_with
#print axioms partitioned_with
end Erdos132.QuadraticPalette
