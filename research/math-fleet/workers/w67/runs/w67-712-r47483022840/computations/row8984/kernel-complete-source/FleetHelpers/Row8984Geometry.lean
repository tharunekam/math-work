import FleetHelpers.Row8984Rules
import FleetHelpers.SixAlcovedCone

noncomputable section
namespace FleetHelpers.Row8984
open scoped BigOperators
open SixAlcoved

def rankRays (p : RankWord) (h i : I) : ℤ :=
  if inside (ends p i).1 (ends p i).2 h.val then 1 else 0

theorem rank_cast (p : RankWord) : castRays (rankRays p) = rayVector p := by
  funext h i
  simp only [castRays,rankRays,rayVector]
  split <;> norm_num

private theorem divide_generators (r : I → I → ℝ) (y : I → ℝ)
    (hy : ConeCertificates.generated r y) :
    ConeCertificates.generated r ((1/3 : ℝ) • y) := by
  obtain ⟨a,nn,rfl⟩ := hy
  refine ⟨fun j => (1/3 : ℝ)*a j,fun j => mul_nonneg (by norm_num) (nn j),?_⟩
  simp only [Finset.smul_sum,smul_smul]

theorem on_diffuse_simplex (covered : ∀ p ∈ catalog, Good (rankRays p))
    (x : I → ℝ) (nn : ∀ i, 0 ≤ x i) (cap : ∀ i, x i ≤ 1/3)
    (mass : ∑ i, x i = 1)
    (stationary : ∀ t, StationaryForms.slice tensor x t = CubicForms.score tensor x) :
    CubicForms.score tensor x ≤ 5/9 := by
  let y : Six := ⟨3*x 0,3*x 1,3*x 2,3*x 3,3*x 4,3*x 5⟩
  have hnn (i : I) : 0 ≤ 3*x i := mul_nonneg (by norm_num) (nn i)
  have hcap (i : I) : 3*x i ≤ 1 := by linarith only [cap i]
  have hy : nonnegative y := ⟨hnn 0,hnn 1,hnn 2,hnn 3,hnn 4,hnn 5⟩
  have hc : atMostOne y := ⟨hcap 0,hcap 1,hcap 2,hcap 3,hcap 4,hcap 5⟩
  have ht : total y = 3 := by
    have sumMass := mass
    simp [Fin.sum_univ_succ] at sumMass
    change x 0+(x 1+(x 2+(x 3+(x 4+x 5))))=1 at sumMass
    dsimp [total,y]
    linarith only [sumMass]
  obtain ⟨p,hp,cone⟩ := hypersimplex_generated y hy hc ht
  have scaled := divide_generators (rayVector p) (toCoordinates y) cone
  have identity : (1/3 : ℝ) • toCoordinates y = x := by
    funext i
    fin_cases i <;> simp [y,toCoordinates,Pi.smul_apply,smul_eq_mul]
  rw [identity,← rank_cast] at scaled
  exact covered p hp x scaled mass stationary
end FleetHelpers.Row8984
