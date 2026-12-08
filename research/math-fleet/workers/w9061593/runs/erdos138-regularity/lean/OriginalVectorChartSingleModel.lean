import OriginalVectorPlanarChart
import Mathlib.Combinatorics.Pigeonhole

namespace E138Regularity.PhysicalProbeSampling
open Finset

/-- Fix one joint biaffine vector label for all retained original sites.
The resulting density and ambient chart size are independent of the
number of output coordinates. -/
theorem original_vector_chart_single_model {I : Type*} {p out B : ℕ} [Fact p.Prime]
    {A : Finset (Fin 2 → ZMod p)} {ξ : (Fin 2 → ZMod p) → I → ZMod out} {δ η : ℝ}
    (C : OriginalVectorPlanarChart p out B A ξ δ) (dp : 0≤δ) (ep : 0<η)
    (count : (C.J:ℝ)*η^3≤8192) :
    ∃ j : Fin C.J, ∃ T ⊆ C.marks, (δ*η^3/8192)*((C.w*C.h:ℕ):ℝ)≤T.card ∧
      ∀ z ∈ T, let site : Fin 2 → ZMod p :=
          ![C.base 0+C.q*(z.1.val:ZMod p),C.base 1+C.q*(z.2.val:ZMod p)]
        site ∈ A ∧ ∀ i, ξ site i=C.a j i+(z.1.val:ZMod out)*C.b j i+
          (z.2.val:ZMod out)*C.c j i+((z.1.val:ZMod out)*(z.2.val:ZMod out))*C.e j i := by
  classical
  letI : Nonempty (Fin C.J) := ⟨⟨0,C.jp⟩⟩
  let label (z : Fin C.w × Fin C.h) : Fin C.J :=
    if hit : z ∈ C.marks then Classical.choose (C.faithful z hit).2 else ⟨0,C.jp⟩
  let V : ℝ := (C.w*C.h:ℕ)
  let gain := δ*η^3/8192*V
  have capped : (C.J:ℝ)*η^3/8192≤1 := (div_le_one (by norm_num)).mpr count
  have paid : (C.J:ℝ)*gain≤C.marks.card := calc
    _ = (δ*V)*((C.J:ℝ)*η^3/8192) := by dsimp only [gain]; ring
    _ ≤ (δ*V)*1 := mul_le_mul_of_nonneg_left capped (mul_nonneg dp (Nat.cast_nonneg _))
    _ ≤ _ := by simpa only [mul_one,V] using C.dense
  obtain ⟨j,_,large⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s:=C.marks) (t:=(univ : Finset (Fin C.J))) (f:=label)
    (fun _ _ => mem_univ _) univ_nonempty (by simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using paid)
  refine ⟨j,C.marks.filter (fun z => label z=j),filter_subset _ _,large,?_⟩
  intro z hz
  obtain ⟨hm,same⟩ := mem_filter.mp hz
  refine ⟨(C.faithful z hm).1,?_⟩
  have eq : Classical.choose (C.faithful z hm).2=j := by simpa only [label,dif_pos hm] using same
  rw [←eq]
  exact Classical.choose_spec (C.faithful z hm).2

end E138Regularity.PhysicalProbeSampling
