import CommonOriginalHeightTranslate
import FreezeActualOriginalDirectionChart
import OriginalRowAffineOnCommonStep

namespace E138Regularity.PhysicalProbeSampling
open Finset OMA.AP4Counting E138Regularity.Higher E138Regularity.OriginalMixedMark
open scoped BigOperators

def FrozenOriginalDirectionRectangle.direction {I : Type*} {p out J : ℕ} [Fact p.Prime]
    {c : TruePhysicalChartPackage 1 p I out} {γ δ : ℝ}
    (Γ : FrozenOriginalDirectionRectangle J c γ δ) (z : Fin Γ.w × Fin Γ.h) : Fin 2 → ZMod p :=
  ![Γ.base 0+Γ.step*(z.1.val:ZMod p),Γ.base 1+Γ.step*(z.2.val:ZMod p)]

/-- Genuine original marked sites in a common three-dimensional box.
Every retained direction uses its own actual vertical mixed increment
on the same physical stride. All four original transverse corners
belong to the original domain at every supported height. -/
structure OriginalAffineMixedHeightBox {I : Type*} {p out J : ℕ} [Fact p.Prime]
    {c : TruePhysicalChartPackage 1 p I out} {γ δ : ℝ}
    (Γ : FrozenOriginalDirectionRectangle J c γ δ)
    (A : Finset ((Fin 2 → ZMod p) × ZMod p))
    (F : (Fin 2 → ZMod p) → ZMod p → (I → ZMod out)) where
  baseHeight : ZMod p
  marks : Finset ((Fin Γ.w × Fin Γ.h) × Fin J)
  mass : (δ*γ)*(((Γ.w*Γ.h)*J:ℕ):ℝ)≤marks.card
  intercept : (Fin Γ.w × Fin Γ.h) → I → ZMod out
  actual : ∀ u ∈ marks,
    let h := Γ.direction u.1
    let y := baseHeight+u.2.val • Γ.step
    u.1 ∈ Γ.marks ∧ h ∈ c.directions ∧ y ∈ c.heights h ∧
      (∀ U, (corner c.origin h U,y) ∈ A) ∧
      mixed (fun w => F w y) c.origin h=intercept u.1+u.2.val • c.vertical h Γ.step

theorem freeze_true_mixed_original_heights {I : Type*} {p out J : ℕ} [Fact p.Prime]
    {c : TruePhysicalChartPackage 1 p I out} {γ δ : ℝ}
    (Γ : FrozenOriginalDirectionRectangle J c γ δ) (jp : 0<J) (dp : 0≤δ)
    (A : Finset ((Fin 2 → ZMod p) × ZMod p)) (F : (Fin 2 → ZMod p) → ZMod p → (I → ZMod out))
    (axes : List (Equiv.Perm (Fin 2))) (v : ℕ) (r : ℝ) (good : c.genuine A F axes v r) :
    Nonempty (OriginalAffineMixedHeightBox Γ A F) := by
  classical
  let U (z : Fin Γ.w × Fin Γ.h) := c.heights (Γ.direction z)
  have dense (z) (hz : z ∈ Γ.marks) : δ*(Fintype.card (ZMod p):ℝ)≤(U z).card := by
    simpa only [ZMod.card] using (Γ.actual z hz).2.1
  obtain ⟨a,mass⟩ := common_original_height_translate Γ.marks U (fun k : Fin J => k.val • Γ.step) δ dense
  let S := univ.filter (fun u : (Fin Γ.w × Fin Γ.h) × Fin J => u.1 ∈ Γ.marks ∧ a+u.2.val • Γ.step ∈ U u.1)
  let row (z : Fin Γ.w × Fin Γ.h) := univ.filter (fun k : Fin J => a+k.val • Γ.step ∈ U z)
  have lin (z) (hz : z ∈ Γ.marks) : ∃ b : I → ZMod out, ∀ k ∈ row z,
      mixed (fun w => F w (a+k.val • Γ.step)) c.origin (Γ.direction z)=
        b+k.val • c.vertical (Γ.direction z) Γ.step := by
    let h := Γ.direction z
    have hd : h ∈ c.directions := (Γ.actual z hz).1
    obtain ⟨_,zero,localLaw,_⟩ := good.2.2.1 h hd
    have prefix (k : ℕ) (bound : k≤2*J) : k • Γ.step ∈ complexBohr (c.generators h) 1 :=
      mem_filter.mpr ⟨mem_univ _,fun χ hc => (Γ.actual z hz).2.2 χ hc k bound⟩
    have step : Γ.step ∈ complexBohr (c.generators h) 1 := by simpa using prefix 1 (by omega)
    exact original_row_affine_on_common_step J a Γ.step (row z)
      (fun y => mixed (fun w => F w y) c.origin h) (c.vertical h) (complexBohr (c.generators h) 1)
      zero step (fun k hk => prefix k (by omega)) localLaw
      (fun i hi j hj => good.2.2.2.2 h hd _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2)
  let intercept (z : Fin Γ.w × Fin Γ.h) : I → ZMod out :=
    if hz : z ∈ Γ.marks then Classical.choose (lin z hz) else 0
  refine ⟨⟨a,S,?_,intercept,?_⟩⟩
  · have scale := mul_le_mul_of_nonneg_left Γ.mass dp
    have M : δ*(Γ.marks.card:ℝ)*(J:ℝ)≤(S.card:ℝ) := by simpa only [Fintype.card_fin] using mass
    calc
      _ = (δ*(γ*((Γ.w*Γ.h:ℕ):ℝ)))*(J:ℝ) := by push_cast; ring
      _ ≤ δ*(Γ.marks.card:ℝ)*(J:ℝ) := mul_le_mul_of_nonneg_right scale (by positivity)
      _ ≤ _ := M
  · intro u hu
    obtain ⟨hz,hy⟩ := (mem_filter.mp hu).2
    let h := Γ.direction u.1
    have hd : h ∈ c.directions := (Γ.actual u.1 hz).1
    refine ⟨hz,hd,hy,good.2.2.2.1 h hd _ hy,?_⟩
    have hk : u.2 ∈ row u.1 := mem_filter.mpr ⟨mem_univ _,hy⟩
    simpa only [intercept,dif_pos hz] using (Classical.choose_spec (lin u.1 hz)) u.2 hk

end E138Regularity.PhysicalProbeSampling
