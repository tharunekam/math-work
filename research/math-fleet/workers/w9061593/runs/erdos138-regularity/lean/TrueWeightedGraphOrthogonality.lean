import GenuineSelectedGraphMoment

open scoped BigOperators ComplexConjugate
open Finset Classical OMA.AP4Counting

namespace E138Regularity.PhysicalProbeSampling

private theorem separate_graph_quad {G T : Type*} [AddCommGroup G] [Fintype T] [AddCommGroup T]
    (φ : G → AddChar T ℂ) (d x y : G) :
    (𝔼 t : T, φ x t*conj (φ (x+d) t)*conj (φ y t)*φ (y+d) t)=
      if φ (x+d)-φ x=φ (y+d)-φ y then (1:ℂ) else 0 := by
  classical
  let a := φ (x+d)-φ x
  let b := φ (y+d)-φ y
  have point (t : T) : φ x t*conj (φ (x+d) t)*conj (φ y t)*φ (y+d) t=conj (a t)*b t := by
    dsimp only [a,b]
    simp [AddChar.sub_apply,AddChar.map_neg_eq_conj,map_mul]
    <;> ring
  simp_rw [point]
  simpa only [RCLike.wInner_cWeight_eq_expect,RCLike.inner_apply,mul_comm] using
    AddChar.wInner_cWeight_eq_boole (R:=ℂ) a b

private theorem average_graph_quad_weights {G T : Type*} [AddCommGroup G] [Fintype T] [AddCommGroup T]
    (θ : G → ℝ) (φ : G → AddChar T ℂ) (d x y : G) :
    let f (t : T) (h : G) := (θ h:ℂ)*φ h t
    (𝔼 t : T, (f t x*conj (f t (x+d))*conj (f t y)*f t (y+d)).re)=
      if φ (x+d)-φ x=φ (y+d)-φ y then θ x*θ (x+d)*θ y*θ (y+d) else 0 := by
  classical
  intro f
  let w : ℝ := θ x*θ (x+d)*θ y*θ (y+d)
  have point (t : T) : f t x*conj (f t (x+d))*conj (f t y)*f t (y+d)=
      (w:ℂ)*(φ x t*conj (φ (x+d) t)*conj (φ y t)*φ (y+d) t) := by
    simp only [f,w,map_mul,Complex.conj_ofReal,Complex.ofReal_mul]
    ring
  simp_rw [point]
  rw [←Complex.re_expect,←mul_expect,separate_graph_quad]
  split_ifs <;> simp [w]

theorem true_weighted_graph_fourth_identity {G T : Type*} [Fintype G] [AddCommGroup G] [Fintype T] [AddCommGroup T]
    (θ : G → ℝ) (φ : G → AddChar T ℂ) :
    (𝔼 t : T, ∑ χ : AddChar G ℂ, ‖fourierCoeff (fun h => (θ h:ℂ)*φ h t) χ‖^4)=
      𝔼 d : G, 𝔼 x : G, 𝔼 y : G, if φ (x+d)-φ x=φ (y+d)-φ y
        then θ x*θ (x+d)*θ y*θ (y+d) else 0 := by
  classical
  let f (t : T) (h : G) := (θ h:ℂ)*φ h t
  let quad (t : T) (d x y : G) := (f t x*conj (f t (x+d))*conj (f t y)*f t (y+d)).re
  have moments (t : T) : (∑ χ : AddChar G ℂ, ‖fourierCoeff (f t) χ‖^4)=
      𝔼 d : G, 𝔼 x : G, 𝔼 y : G, quad t d x y := by
    convert complex_fourth_moment_expansion (f t) using 1
    apply sum_congr rfl
    intro χ _
    rw [Complex.normSq_eq_norm_sq]
    ring
  change (𝔼 t : T, ∑ χ : AddChar G ℂ, ‖fourierCoeff (f t) χ‖^4)=_
  simp_rw [moments]
  rw [expect_comm]
  apply expect_congr rfl
  intro d _
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  rw [expect_comm]
  apply expect_congr rfl
  intro y _
  exact average_graph_quad_weights θ φ d x y

end E138Regularity.PhysicalProbeSampling
