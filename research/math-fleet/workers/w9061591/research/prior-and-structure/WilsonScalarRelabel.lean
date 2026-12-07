import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

noncomputable section
namespace W9061591.WilsonRescaling
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter
open scoped Topology BigOperators

def relabel {g : GaugeGroup} (C : WilsonFamily g) (E : Type)
    (label : E → C.Token) (weight : E → ℂ) : WilsonFamily g :=
  { C with
    Token := E
    insertion := fun N p v x U => weight v * C.insertion N p (label v) x U }

theorem regular {g : GaugeGroup} {C : WilsonFamily g} (h : WilsonRegularity C)
    {E : Type} (label : E → C.Token) (weight : E → ℂ) :
    WilsonRegularity (relabel C E label weight) := by
  refine ⟨h.running,fun N p v x => continuous_const.mul (h.continuous N p (label v) x),?_,?_⟩
  · intro N p v x t U
    exact congrArg (fun z => weight v*z) (h.invariant N p (label v) x t U)
  · intro v
    obtain ⟨stencil,locality⟩ := h.localSupport (label v)
    refine ⟨stencil,?_⟩
    intro N p x
    dsimp only
    intro U V eq
    exact congrArg (fun z => weight v*z) (locality N p x U V eq)

theorem moment {g : GaugeGroup} (C : WilsonFamily g) {E : Type}
    (label : E → C.Token) (weight : E → ℂ) (N p : ℕ) {n : ℕ}
    (v : Fin n → E) (x : Fin n → Site (C.period p*C.denominator N)) :
    (relabel C E label weight).finiteMoment N p v x =
    (∏ i, weight (v i))*C.finiteMoment N p (label ∘ v) x := by
  simp only [WilsonFamily.finiteMoment,relabel,Function.comp_apply,Finset.prod_mul_distrib]
  exact integral_const_mul (∏ i, weight (v i)) (fun U => ∏ i, C.insertion N p (label (v i)) (x i) U)

theorem smear {g : GaugeGroup} (C : WilsonFamily g) {E : Type}
    (label : E → C.Token) (weight : E → ℂ) (N p : ℕ) {n : ℕ}
    (v : Fin n → E) (t : WilsonFamily.SeparatedTest n) :
    (relabel C E label weight).smear N p v t =
    (∏ i, weight (v i))*C.smear N p (label ∘ v) t := by
  let w := ∏ i, weight (v i)
  let m := (C.mesh N : ℂ)^(4*n)
  let a := fun x : Fin n → Site (C.period p*C.denominator N) =>
    t (WithLp.toLp 2 fun i => C.place N p (x i))
  let b := fun x => C.finiteMoment N p (label ∘ v) x
  let X := Fin n → Site (C.period p*C.denominator N)
  have point (x : X) : (relabel C E label weight).finiteMoment N p v x = w*b x :=
    moment C label weight N p v x
  change m * (∑ x : X, a x * (relabel C E label weight).finiteMoment N p v x) = w*(m*∑ x, a x*b x)
  simp_rw [point]
  calc
    _ = m * (∑ x, w * (a x*b x)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem converges {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    {K : {n : ℕ} → (Fin n → C.Token) → Points n → ℂ} (cv : C.Converges order K)
    {E : Type} (label : E → C.Token) (weight : E → ℂ) :
    (relabel C E label weight).Converges order
      (fun v x => (∏ i, weight (v i)) * K (label ∘ v) x) := by
  intro n v t
  let w := ∏ i, weight (v i)
  obtain ⟨suitable,row,inside,outside⟩ := cv n (label ∘ v) t
  refine ⟨suitable,fun p => w*row p,?_,?_⟩
  · intro p ok
    exact ((inside p ok).const_mul w).congr' (Eventually.of_forall fun N =>
      (smear C label weight N p v t).symm)
  · have eq : (∫ x, t x * (w*K (label ∘ v) x)) = w * ∫ x, t x*K (label ∘ v) x := by
      simp_rw [mul_left_comm _ w]
      rw [integral_const_mul]
    change Tendsto (fun k => w*row (order k)) atTop (𝓝 (∫ x, t x*(w*K (label ∘ v) x)))
    rw [eq]
    exact outside.const_mul w

end W9061591.WilsonRescaling
end
