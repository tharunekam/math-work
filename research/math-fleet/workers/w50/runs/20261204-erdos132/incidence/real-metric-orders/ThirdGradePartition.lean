import ThirdGradeEndpoints

namespace Erdos132.ThirdGradeGeometry
open Finset Erdos132.PlanarGram Erdos132.ThirdGradeKernel
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

private theorem scaled_square (c : ℝ) (x y : Plane) :
    sqDist (c • x) (c • y)=c^2*sqDist x y := by
  simp only [sqDist,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

/-- Frequency bound for an arbitrary common scale, needed when the two
internal distances of the original set are d and √3 d. -/
theorem scaled_ordered (A : Finset Plane) (palette : List Nat)
    {k : Nat} (kp : k≠0) {c r : ℝ} (cp : 0<c) (square : c^2*r^2=(k:ℝ))
    (realizes : ∀ x∈A, ∀ y∈A, x≠y → ∃ t∈palette, c^2*sqDist x y=(t:ℝ))
    (grade : paletteCheck palette k=true) :
    (A.offDiag.filter (fun e => dist e.1 e.2=r)).card≤2*A.card := by
  classical
  let f (x : Plane) := c • x
  let V := A.image f
  have inj : Function.Injective f := by
    intro x y eq
    have h := congrArg (fun v : Plane => c⁻¹ • v) eq
    simpa [f,smul_smul,cp.ne'] using h
  have vp : ∀ x∈V, ∀ y∈V, x≠y → ∃ t∈palette, sqDist x y=(t:ℝ) := by
    intro x hx y hy xy
    obtain ⟨x₀,hx₀,rfl⟩ := mem_image.mp hx
    obtain ⟨y₀,hy₀,rfl⟩ := mem_image.mp hy
    obtain ⟨t,ht,eq⟩ := realizes _ hx₀ _ hy₀ (fun e => xy (congrArg f e))
    exact ⟨t,ht,(scaled_square c x₀ y₀).trans eq⟩
  have bound := palette_actual V palette k vp grade
  rw [if_neg kp] at bound
  have sz : V.card=A.card := card_image_of_injective _ inj
  rw [←sz]
  apply le_trans _ bound
  apply card_le_card_of_injOn (fun e : Plane×Plane => (f e.1,f e.2))
  · rintro ⟨x,y⟩ h
    obtain ⟨ha,eq⟩ := mem_filter.mp h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp ha
    refine mem_filter.mpr ⟨mem_offDiag.mpr
      ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hy,fun e => ne (inj e)⟩,?_⟩
    change sqDist (c • x) (c • y)=(k:ℝ)
    rw [scaled_square,sqDist,eq,square]
  · intro p _ q _ h
    exact Prod.ext (inj (congrArg Prod.fst h)) (inj (congrArg Prod.snd h))

/-- Charge all occurrences of a fixed target to the disjoint site
regions containing them. The local spectrum may omit palette colors. -/
theorem partition_frequency {ι : Type*} (A : Finset Plane) (region : Plane→ι)
    (palette : List Nat) {k : Nat} (kp : k≠0) {c r : ℝ} (cp : 0<c)
    (square : c^2*r^2=(k:ℝ))
    (same_region : ∀ x∈A, ∀ y∈A, dist x y=r → region x=region y)
    (realizes : ∀ x∈A, ∀ y∈A, x≠y → region x=region y →
      ∃ t∈palette, c^2*sqDist x y=(t:ℝ))
    (grade : paletteCheck palette k=true) : pairMultiplicity A r≤A.card := by
  classical
  let C (j : ι) := A.filter (fun x => region x=j)
  let I := A.image region
  let E := A.offDiag.filter (fun e => dist e.1 e.2=r)
  have per (j : ι) : (E.filter (fun e => region e.1=j)).card≤2*(C j).card := by
    apply le_trans _ (scaled_ordered (C j) palette kp cp square ?_ grade)
    · apply card_le_card
      rintro ⟨x,y⟩ h
      obtain ⟨he,hxj⟩ := mem_filter.mp h
      obtain ⟨ho,eq⟩ := mem_filter.mp he
      obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp ho
      have hyj := (same_region x hx y hy eq).symm.trans hxj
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
       _ = 2*A.card := by rw [← mul_sum,← parts]

#print axioms scaled_ordered
#print axioms partition_frequency
end Erdos132.ThirdGradeGeometry
