import ActualAmbientFourierWordExpansion
import AmbientProductFourierNullMass
import QuadraticWeylOriginalHits

namespace E138Regularity.Higher
open Finset OMA.PowerRecurrence
open scoped BigOperators

/-- The actual bounded integer normal belonging to a pair of words. -/
def originalAmbientWordNormal {d W : ℕ} (x y : Fin d → Fin W) (i : Fin d) : ℤ :=
  ((x i).val:ℤ)-((y i).val:ℤ)

theorem original_ambient_word_normal_bound {d W : ℕ} (x y : Fin d → Fin W) (i : Fin d) :
    |originalAmbientWordNormal x y i|≤(W:ℤ) := by
  have a := (x i).isLt
  have b := (y i).isLt
  apply abs_le.mpr
  dsimp only [originalAmbientWordNormal]
  omega

/-- The physical squared word filter has an exact finite expansion on
the bounded ambient integer normals. Every pair of identical words
gives a constant term in every rational subspace. -/
theorem actual_ambient_squared_word_expansion (d m L : ℕ) (mp : 0<m) (lp : 0<L) (θ : Fin d → ℝ) :
    let I := Fin d → Fin (m*L)
    let w := fun x : I => ∏ i, originalFourierWordWeight m L mp lp (x i)
    let P := ∏ i, (originalDirichletMean L (θ i))^m
    P*starRingEnd ℂ P =
      ∑ z : I × I, ((w z.1*w z.2:ℝ):ℂ)*
        recurPhase (∑ i, (originalAmbientWordNormal z.1 z.2 i:ℝ)*θ i) := by
  classical
  intro I w P
  let φ := fun x : I => ∑ i, ((x i).val:ℝ)*θ i
  have expand : P=∑ x : I, (w x:ℂ)*recurPhase (φ x) :=
    actual_ambient_word_expansion d m L mp lp θ
  have chord (x y : I) : φ x-φ y=∑ i,(originalAmbientWordNormal x y i:ℝ)*θ i := by
    dsimp only [φ]
    rw [←sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [originalAmbientWordNormal,Int.cast_sub,Int.cast_natCast,sub_mul]
  rw [expand,map_sum,sum_mul,Fintype.sum_prod_type]
  refine sum_congr rfl (fun x _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  rw [map_mul,Complex.conj_ofReal,Complex.ofReal_mul,←chord,←actual_original_phase_chord]
  ring

end E138Regularity.Higher
