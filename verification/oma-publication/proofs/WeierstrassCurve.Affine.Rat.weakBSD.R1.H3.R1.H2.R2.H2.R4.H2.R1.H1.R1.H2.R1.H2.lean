import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-! Each Gaussian norm fiber embeds in a finite box of integral coordinates. -/

-- Credit: @tharunekam
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro n
  let B := Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)
  have bound (a b : ℤ) (h : a ^ 2 + b ^ 2 = (n : ℤ)) : a ∈ B := by
    apply Finset.mem_Icc.mpr
    constructor <;> nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1), sq_nonneg b,
      show (0 : ℤ) ≤ n by positivity]
  let F := {z : GaussianInt // z.norm = (n : ℤ)}
  have coords (z : F) : z.1.re ^ 2 + z.1.im ^ 2 = (n : ℤ) := by
    calc
      z.1.re ^ 2 + z.1.im ^ 2 = z.1.norm := by rw [Zsqrtd.norm]; ring
      _ = (n : ℤ) := z.2
  let embed (z : F) : (↥B × ↥B) :=
    (⟨z.1.re, bound z.1.re z.1.im (coords z)⟩,
     ⟨z.1.im, bound z.1.im z.1.re ((add_comm (z.1.im ^ 2) (z.1.re ^ 2)).trans (coords z))⟩)
  apply Finite.of_injective embed
  intro z w h
  apply Subtype.ext
  apply Zsqrtd.ext
  · exact congrArg (fun p : ↥B × ↥B => (p.1 : ℤ)) h
  · exact congrArg (fun p : ↥B × ↥B => (p.2 : ℤ)) h
