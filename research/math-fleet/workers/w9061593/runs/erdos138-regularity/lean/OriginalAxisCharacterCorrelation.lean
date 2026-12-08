import OriginalMixedLineInvariant
import OriginalTransverseFourierAlgebra

open scoped BigOperators ComplexConjugate
open Finset Classical OMA.AP4Counting E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

variable {J G V : Type*} [Fintype J] [DecidableEq J] [AddCommGroup G] [AddCommGroup V]

private def axisVertex (x h : J → G) (i : J) (t : G) (S : Finset J) : J → G :=
  Function.update (corner x h S) i t

omit [Fintype J] in
private theorem axis_lower_vertex (x h : J → G) (i : J) (t b : G) (S : Finset J) (hi : i ∉ S) :
    corner (Function.update x i t) (Function.update h i b) S = axisVertex x h i t S := by
  funext j
  by_cases eq : j=i
  · subst j
    simp [corner,axisVertex,hi]
  · simp [corner,axisVertex,eq]

omit [Fintype J] in
private theorem axis_upper_vertex (x h : J → G) (i : J) (t b : G) (S : Finset J) :
    corner (Function.update x i t) (Function.update h i b) (insert i S) = axisVertex x h i (t+b) S := by
  funext j
  by_cases eq : j=i
  · subst j
    simp [corner,axisVertex]
  · simp [corner,axisVertex,eq]

private def axisAlive (A : Set (J → G)) (x h : J → G) (i : J) (t : G) : Prop :=
  ∀ S ∈ (univ.erase i).powerset, axisVertex x h i t S ∈ A

private def axisMark (F : (J → G) → V) (x h : J → G) (i : J) (t : G) : V :=
  signedCornerSum (univ.erase i) (fun S => F (axisVertex x h i t S))

private theorem axis_alive_pair (A : Set (J → G)) (x h : J → G) (i : J) (t b : G) :
    (∀ S, corner (Function.update x i t) (Function.update h i b) S ∈ A) ↔
      axisAlive A x h i t ∧ axisAlive A x h i (t+b) := by
  classical
  constructor
  · intro all
    constructor
    · intro S hS
      have hi : i ∉ S := fun mem => (notMem_erase i univ) (mem_powerset.mp hS mem)
      rw [←axis_lower_vertex x h i t b S hi]
      exact all S
    · intro S _
      rw [←axis_upper_vertex x h i t b S]
      exact all _
  · rintro ⟨lower,upper⟩ S
    have sub : S.erase i ∈ (univ.erase i).powerset :=
      mem_powerset.mpr (erase_subset_erase i (subset_univ S))
    by_cases mem : i ∈ S
    · have hu := upper (S.erase i) sub
      rw [←axis_upper_vertex x h i t b (S.erase i),insert_erase mem] at hu
      exact hu
    · have hl := lower (S.erase i) sub
      rw [erase_eq_of_notMem mem,←axis_lower_vertex x h i t b S mem] at hl
      exact hl

private theorem axis_mark_pair (F : (J → G) → V) (x h : J → G) (i : J) (t b : G) :
    mixed F (Function.update x i t) (Function.update h i b) =
      axisMark F x h i (t+b)-axisMark F x h i t := by
  classical
  let T : Finset J := univ.erase i
  have hi : i ∉ T := by simp [T]
  have split : insert i T=univ := by simp [T]
  unfold mixed
  rw [←split,split_signed_corner_sum T i hi]
  change _=(∑ S ∈ T.powerset, (-1:ℤ)^(T.card-S.card) • F (axisVertex x h i (t+b) S))-
    ∑ S ∈ T.powerset, (-1:ℤ)^(T.card-S.card) • F (axisVertex x h i t S)
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro S hS
  have ni : i ∉ S := fun mem => hi (mem_powerset.mp hS mem)
  rw [axis_upper_vertex,axis_lower_vertex x h i t b S ni,smul_sub]

private noncomputable def axisAmplitude (A : Set (J → G)) (F : (J → G) → V) (χ : AddChar V ℂ)
    (x h : J → G) (i : J) (t : G) : ℂ :=
  if axisAlive A x h i t then χ (axisMark F x h i t) else 0

/-- Fix every original transverse coordinate except one. The complete signed
output of the genuine surviving rectangle produces exactly one physical
autocorrelation in the remaining direction. -/
theorem original_axis_mark_is_correlation [Fintype G] [Fintype V]
    (A : Set (J → G)) (F : (J → G) → V) (χ : AddChar V ℂ)
    (x h : J → G) (i : J) :
    physicalFourierAlgebra (fun b => 𝔼 t : G,
      if ∀ S, corner (Function.update x i t) (Function.update h i b) S ∈ A
      then χ (mixed F (Function.update x i t) (Function.update h i b)) else 0) ≤ 1 := by
  classical
  let f := axisAmplitude A F χ x h i
  have eq (b t : G) :
      (if ∀ S, corner (Function.update x i t) (Function.update h i b) S ∈ A
       then χ (mixed F (Function.update x i t) (Function.update h i b)) else 0) =
      conj (f t)*f (t+b) := by
    simp only [axis_alive_pair,axis_mark_pair,f,axisAmplitude]
    by_cases l : axisAlive A x h i t <;> by_cases u : axisAlive A x h i (t+b) <;>
      simp [l,u,AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj,mul_comm]
  have cap (t : G) : ‖f t‖ ≤ 1 := by
    dsimp only [f,axisAmplitude]
    split_ifs <;> simp [AddChar.norm_apply]
  simp_rw [eq]
  exact original_autocorrelation_fourier_algebra f cap

end E138Regularity.PhysicalProbeSampling
