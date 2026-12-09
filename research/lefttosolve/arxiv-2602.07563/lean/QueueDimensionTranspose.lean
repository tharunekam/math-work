import GhostPhysicalTriangle
import GhostColumnMeasure

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundQueueDimensionTranspose
open WastlundExponentialBoard WastlundGhostColumnMeasure WastlundGhostZeroEndpoint
open WastlundGhostPhysicalTriangle

abbrev Board (m n : ℕ) := Fin m → Fin n → ℝ
abbrev Flat (m n : ℕ) := (Fin m × Fin n) → ℝ
abbrev cellLaw (m n : ℕ) : Measure (Flat m n) := Measure.pi fun _ => expMeasure (1:ℝ)

def flat (m n : ℕ) : Board m n ≃ᵐ Flat m n where
  toFun a e := a e.1 e.2
  invFun v r c := v (r,c)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun a : Board m n => fun e : Fin m × Fin n => a e.1 e.2)
    fun_prop
  measurable_invFun := by
    change Measurable (fun v : Flat m n => fun r c => v (r,c))
    fun_prop

theorem flatLaw (m n : ℕ) : MeasurePreserving (flat m n) (boardLaw m n) (cellLaw m n) := by
  classical
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  refine ⟨(flat m n).measurable,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (flat m n).measurable (MeasurableSet.univ_pi hs)]
  have he : (flat m n) ⁻¹' (univ.pi s) =
      univ.pi (fun r : Fin m => univ.pi (fun c : Fin n => s (r,c))) := by
    ext a
    change (∀ e ∈ (univ : Set (Fin m × Fin n)), a e.1 e.2 ∈ s e) ↔
      (∀ r ∈ (univ : Set (Fin m)), ∀ c ∈ (univ : Set (Fin n)), a r c ∈ s (r,c))
    simp only [Set.mem_univ,forall_true_left,Prod.forall]
  rw [he]
  simp only [boardLaw,rowLaw,Measure.pi_pi,Fintype.prod_prod_type]

def flip (m n : ℕ) : Board m n ≃ᵐ Board n m :=
  (flat m n).trans ((coord (Equiv.prodComm (Fin m) (Fin n))).trans (flat n m).symm)

theorem flip_apply (m n : ℕ) (a : Board m n) (c : Fin n) (r : Fin m) :
    flip m n a c r = a r c := by
  exact evalCoord (Equiv.prodComm (Fin m) (Fin n)) (flat m n a) (r,c)

theorem flipLaw (m n : ℕ) : MeasurePreserving (flip m n) (boardLaw m n) (boardLaw n m) := by
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  have h : MeasurePreserving (coord (Equiv.prodComm (Fin m) (Fin n))) (cellLaw m n) (cellLaw n m) :=
    measurePreserving_piCongrLeft (fun _ : Fin n × Fin m => expMeasure (1:ℝ)) _
  exact (MeasurePreserving.symm (flat n m) (flatLaw n m)).comp (h.comp (flatLaw m n))

theorem flipMinCost (k m n : ℕ) (a : Board m n) :
    minCost k n m (flip m n a) = minCost k m n a := by
  unfold minCost
  congr 1
  ext x
  constructor
  · rintro ⟨c,r,h⟩
    exact ⟨r,c,by simpa only [flip_apply] using h⟩
  · rintro ⟨r,c,h⟩
    exact ⟨c,r,by simpa only [flip_apply] using h⟩

/-- Row/column symmetry of the actual catalog integral, including every complex
argument and even degenerate dimensions, under the Bochner integral convention. -/
theorem integral_transpose (k m n : ℕ) (z : ℂ) :
    registeredIntegralValue k m n z = registeredIntegralValue k n m z := by
  unfold registeredIntegralValue
  rw [registeredIntegral,registeredIntegral]
  calc
    (∫ a, Complex.exp (z*(minCost k m n a:ℂ)) ∂boardLaw m n) =
      ∫ a, Complex.exp (z*(minCost k n m (flip m n a):ℂ)) ∂boardLaw m n := by
        simp only [flipMinCost]
    _ = _ := (flipLaw m n).integral_comp' (fun b => Complex.exp (z*(minCost k n m b:ℂ)))

end WastlundQueueDimensionTranspose
