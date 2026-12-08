import ThreePositiveOriginalSpatialPlanes
import AssembleOriginalSpatialTrilinear
import RegisteredChartFromOriginalIndexModels

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher OMA.OriginalMultiaffine
open scoped BigOperators

/-- Put the eight original trilinear coefficients into the registered
mask order: the original Fourier integrand takes its height first. -/
theorem original_trilinear_frequency_mask {p : ℕ} (m : Fin 8 → ZMod p) :
    ∃ c : Finset (Fin 3) → ZMod p, ∀ h : Fin 3 → ZMod p,
      physicalFrequency c h=originalSpatialTrilinear m (originalSpatialCycle h) := by
  classical
  let mask : Fin 8 → Finset (Fin 3) := ![∅,{1},{2},{1,2},{0},{0,1},{0,2},{0,1,2}]
  obtain ⟨c,all⟩ := collect_masks mask m
  refine ⟨c,fun h => ?_⟩
  change evaluate c h=_
  rw [all]
  have h01 : (0 : Fin 3)≠1 := by decide
  have h02 : (0 : Fin 3)≠2 := by decide
  have h12 : (1 : Fin 3)≠2 := by decide
  simp [Fin.sum_univ_succ,mask,h01,h02,h12,originalSpatialTrilinear,originalSpatialCycle] <;> ring

/-- Embed the original marked rectangle in the equal-sided cube used by
the physical Fourier endpoint. All three directions keep the genuine
common stride and the height-first permutation. -/
theorem original_spatial_box_cube_average {p B : ℕ} [Fact p.Prime] {d β : ℝ}
    (dp : 0≤d) (bp : 0≤β) (W : (Fin 3 → ZMod p) → ℝ) (wn : ∀ h, 0≤W h)
    (C : OriginalPhysicalSpatialBox p B {v | β≤W (originalSpatialUncycle v)} d) :
    let L := 2*C.K
    let b := originalSpatialUncycle C.base
    B≤L ∧ 0<L ∧ 4*(2*L)≤p ∧
      (β*d/8)≤𝔼 j : Fin 3 → Fin L, W (fun i => b i+C.step*((j i).val:ZMod p)) := by
  classical
  intro L b
  have lp : 0<L := by dsimp only [L]; have := C.positive; omega
  letI : Nonempty (Fin L) := ⟨⟨0,lp⟩⟩
  let Y := Fin 3 → Fin L
  let X := (i : Fin 3) → Fin (C.len i)
  let key (u : X) : Y := originalSpatialUncycle (fun i => (⟨(u i).val,(u i).isLt.trans (C.shape i).2⟩ : Fin L))
  have inj : Function.Injective key := by
    intro u v eq
    have same := congrArg originalSpatialCycle eq
    simp only [key,original_spatial_cycle_uncycle] at same
    funext i
    exact Fin.ext (congrArg Fin.val (congrFun same i))
  let hit := C.marks.map (Function.Embedding.ofInjective key inj)
  let val (j : Y) := W (fun i => b i+C.step*((j i).val:ZMod p))
  have marked (j) (hj : j ∈ hit) : β≤val j := by
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hj
    have eq : (fun i => b i+C.step*((key u i).val:ZMod p))=
        originalSpatialUncycle (fun i => C.base i+(u i).val • C.step) := by
      funext i
      fin_cases i <;> simp [b,key,originalSpatialUncycle,nsmul_eq_mul,mul_comm]
    change β≤W (fun i => b i+C.step*((key u i).val:ZMod p))
    rw [eq]
    exact C.actual u hu
  have xcount : Fintype.card X=(C.len 0*C.len 1)*C.len 2 :=
    (Fintype.card_congr (originalSpatialTripleEquiv C.len)).trans (by simp [Fintype.card_prod])
  have sizes : Fintype.card Y≤8*Fintype.card X := by
    rw [xcount]
    have bound := Nat.mul_le_mul (Nat.mul_le_mul (C.shape 0).1 (C.shape 1).1) (C.shape 2).1
    calc
      _ = 8*((C.K*C.K)*C.K) := by simp [Y,L,Fintype.card_fun]; ring
      _ ≤ _ := Nat.mul_le_mul_left 8 bound
  have density : (β*d/8)*(Fintype.card Y:ℝ)≤β*(hit.card:ℝ) := calc
    _ ≤ (β*d/8)*(8*(Fintype.card X:ℝ)) := mul_le_mul_of_nonneg_left (by exact_mod_cast sizes) (by positivity)
    _ = β*(d*(Fintype.card X:ℝ)) := by ring
    _ ≤ β*(hit.card:ℝ) := mul_le_mul_of_nonneg_left (by simpa only [X,hit,card_map] using C.mass) bp
  have total : β*(hit.card:ℝ)≤∑ j, val j := calc
    _ = ∑ _j ∈ hit, β := by simp [mul_comm]
    _ ≤ ∑ j ∈ hit, val j := sum_le_sum marked
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => wn _)
  have stepPos : 0<C.step.val := Nat.pos_of_ne_zero (fun e => C.nonzero (by
    rw [←ZMod.natCast_zmod_val C.step,e,Nat.cast_zero]))
  have min : C.K≤C.step.val*C.K := by simpa only [one_mul] using Nat.mul_le_mul_right C.K stepPos
  have drift := C.drift
  refine ⟨C.width.trans (by dsimp only [L]; omega),lp,by dsimp only [L]; omega,?_⟩
  rw [Fintype.expect_eq_sum_div_card]
  exact (le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0<Fintype.card Y))).mpr (density.trans total)

end E138Regularity.PhysicalProbeSampling
