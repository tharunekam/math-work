import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
namespace W9061591.WilsonReflection
open MeasureTheory ProbabilityTheory

theorem iid_coordinates {I J X : Type*} [Fintype I] [Fintype J] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (p : I → J) (hp : Function.Injective p) :
    MeasurePreserving (fun z : J → X => fun i => z (p i))
      (Measure.pi (fun _ : J => μ)) (Measure.pi (fun _ : I => μ)) := by
  let law := fun _ : J => μ
  have independent := iIndepFun_pi (μ := law) (X := fun _ => (id : X → X)) (fun _ => aemeasurable_id)
  have chosen := iIndepFun.precomp hp independent
  have each (i) : MeasurePreserving (Function.eval (p i)) (Measure.pi law) μ :=
    measurePreserving_eval law (p i)
  have maps := iIndepFun.map_fun_eq_pi_map (fun i => (each i).measurable.aemeasurable) chosen
  refine ⟨measurable_pi_lambda _ fun i => (each i).measurable,?_⟩
  refine maps.trans ?_
  have equal : (fun i => (Measure.pi law).map (Function.eval (p i))) = (fun _ : I => μ) :=
    funext (fun i => (each i).map_eq)
  exact congrArg Measure.pi equal

abbrev tripleIndex (I : Type*) := I ⊕ (I ⊕ I)

def packTriple {I X : Type*} (q : (I → X) × (I → X) × (I → X)) : tripleIndex I → X :=
  Sum.elim q.1 (Sum.elim q.2.1 q.2.2)

theorem packTriple_measure {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] :
    let prior := Measure.pi (fun _ : I => μ)
    MeasurePreserving (packTriple (I := I) (X := X))
      (prior.prod (prior.prod prior)) (Measure.pi (fun _ : tripleIndex I => μ)) := by
  let π := Measure.pi (fun _ : I => μ)
  let e₁ := MeasurableEquiv.sumPiEquivProdPi (fun _ : I ⊕ I => X)
  let e₂ := MeasurableEquiv.sumPiEquivProdPi (fun _ : tripleIndex I => X)
  have m₁ : MeasurePreserving e₁.symm (π.prod π) (Measure.pi (fun _ : I ⊕ I => μ)) :=
    measurePreserving_sumPiEquivProdPi_symm (X := fun _ : I ⊕ I => X) (fun _ : I ⊕ I => μ)
  have m₂ : MeasurePreserving e₂.symm (π.prod (Measure.pi (fun _ : I ⊕ I => μ)))
      (Measure.pi (fun _ : tripleIndex I => μ)) := measurePreserving_sumPiEquivProdPi_symm
        (X := fun _ : tripleIndex I => X) (fun _ : tripleIndex I => μ)
  exact m₂.comp ((MeasurePreserving.id π).prod m₁)

end W9061591.WilsonReflection
end
