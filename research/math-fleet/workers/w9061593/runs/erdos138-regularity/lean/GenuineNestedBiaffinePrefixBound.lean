import SharpPhysicalTaylorSteps
import LocalBilinearRectangleGenerators

namespace E138Regularity.PhysicalProbeSampling
open OMA.AP4Counting E138Regularity.Higher

noncomputable def originalPhaseDisplacement {K : Type*} [AddCommGroup K]
    (χ : AddChar K ℂ) (x : K) : ℝ := ‖χ x-1‖

theorem original_phase_displacement_add {K : Type*} [AddCommGroup K] [Fintype K]
    (χ : AddChar K ℂ) (x y : K) :
    originalPhaseDisplacement χ (x+y)≤originalPhaseDisplacement χ x+originalPhaseDisplacement χ y := by
  unfold originalPhaseDisplacement
  rw [AddChar.map_add_eq_mul]
  calc
    _ = ‖(χ x-1)+χ x*(χ y-1)‖ := by congr 1; ring
    _ ≤ ‖χ x-1‖+‖χ x*(χ y-1)‖ := norm_add_le _ _
    _ = _ := by rw [norm_mul,χ.norm_apply,one_mul]

theorem original_phase_displacement_mul_nat {K : Type*} [Field K] [Fintype K]
    (χ : AddChar K ℂ) (n : ℕ) (x : K) :
    originalPhaseDisplacement χ ((n:K)*x)≤(n:ℝ)*originalPhaseDisplacement χ x := by
  simpa only [originalPhaseDisplacement,nsmul_eq_mul] using character_nsmul_distance χ x n

/-- Taylor control of one full original biaffine generator on all
prefixes of the inherited height progression. The mixed difference has
one global cubic phase. The two first differences depend only on coarse
origins, and the intercept depends only on the next pair of origins. -/
theorem genuine_nested_biaffine_prefix_bound {K : Type*} [Field K] [Fintype K]
    (χ : AddChar K ℂ) (q c u v w a b : K) (r s t e f i j k : ℕ) :
    let X := a+(r:K)*((e:K)+(s:K)*(i:K))
    let Y := b+(r:K)*((f:K)+(s:K)*(j:K))
    let X₀ := a+(r:K)*(e:K)
    let Y₀ := b+(r:K)*(f:K)
    let Z := q*(r:K)*s*t*(c+u*X₀+v*Y₀+w*X₀*Y₀)
    let Bx := q*(r:K)^2*(s:K)^2*(u+w*b)
    let By := q*(r:K)^2*(s:K)^2*(v+w*a)
    let D := q*(r:K)^3*w
    let N := t*i*s^2*f+t*j*s^2*e+t*i*j*s^3
    originalPhaseDisplacement χ ((k:K)*(q*(r:K)*s*t*(c+u*X+v*Y+w*X*Y)))≤
      (k:ℝ)*(originalPhaseDisplacement χ Z+((t*i:ℕ):ℝ)*originalPhaseDisplacement χ Bx+
        ((t*j:ℕ):ℝ)*originalPhaseDisplacement χ By+(N:ℝ)*originalPhaseDisplacement χ D) := by
  intro X Y X₀ Y₀ Z Bx By D N
  have expansion : q*(r:K)*s*t*(c+u*X+v*Y+w*X*Y) =
      Z+((t*i:ℕ):K)*Bx+((t*j:ℕ):K)*By+(N:K)*D := by
    dsimp only [X,Y,X₀,Y₀,Z,Bx,By,D,N]
    rw [nested_bilinear_frequency_taylor]
    push_cast
    ring
  rw [expansion]
  apply (original_phase_displacement_mul_nat χ k _).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h₁ := original_phase_displacement_add χ Z (((t*i:ℕ):K)*Bx)
  have h₂ := original_phase_displacement_add χ (Z+((t*i:ℕ):K)*Bx) (((t*j:ℕ):K)*By)
  have h₃ := original_phase_displacement_add χ (Z+((t*i:ℕ):K)*Bx+((t*j:ℕ):K)*By) ((N:K)*D)
  have sx := original_phase_displacement_mul_nat χ (t*i) Bx
  have sy := original_phase_displacement_mul_nat χ (t*j) By
  have ds := original_phase_displacement_mul_nat χ N D
  linarith only [h₁,h₂,h₃,sx,sy,ds]

end E138Regularity.PhysicalProbeSampling
