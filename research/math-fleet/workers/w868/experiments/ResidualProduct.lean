import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Real
import W868Draft.ResidualMeasure

set_option autoImplicit false
set_option warningAsError true

namespace W868.ResidualProduct

open MeasureTheory ProbabilityTheory Set

variable {I : Type*} {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (P : (i : I) → Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]

/-- The event that the restriction to S belongs to a prescribed measurable set. -/
def cylinder (S : Set I) (U : Set ((i : S) → X i)) : Set ((i : I) → X i) :=
  (fun (x : (i : I) → X i) (j : S) => x j.val) ⁻¹' U

theorem measurable_cylinder (S : Set I) {U : Set ((i : S) → X i)}
    (hU : MeasurableSet U) : MeasurableSet (cylinder S U) :=
  (measurable_pi_iff.mpr fun (i : S) => measurable_pi_apply i.val) hU

theorem disjoint_cylinders (S T : Set I) (disj : Disjoint S T)
    {U : Set ((i : S) → X i)} {V : Set ((i : T) → X i)}
    (hU : MeasurableSet U) (hV : MeasurableSet V) :
    (Measure.infinitePi P).real (cylinder S U ∩ cylinder T V) =
      (Measure.infinitePi P).real (cylinder S U) * (Measure.infinitePi P).real (cylinder T V) := by
  have coords : iIndepFun (fun (i : I) (x : (j : I) → X j) => x i) (Measure.infinitePi P) :=
    iIndepFun_infinitePi (X := fun i => @id (X i)) (fun _ => measurable_id)
  have split : Indep (cylinderEvents (X := X) S) (cylinderEvents (X := X) T)
      (Measure.infinitePi P) :=
    indep_iSup_of_disjoint (fun i => (measurable_pi_apply (X := X) i).comap_le) coords disj
  have left : MeasurableSet[cylinderEvents (X := X) S] (cylinder S U) :=
    measurable_restrict_cylinderEvents S hU
  have right : MeasurableSet[cylinderEvents (X := X) T] (cylinder T V) :=
    measurable_restrict_cylinderEvents T hV
  exact (congrArg ENNReal.toReal
    (split.indepSet_of_measurableSet left right).measure_inter_eq_mul).trans ENNReal.toReal_mul

/-- Six edge events have a joint realization when their approximations depend on
coordinates disjoint from both the center and the common refinement. -/
theorem sixfold_cylinders (a : Fin 6 → Set ((i : I) → X i))
    (center star : Fin 6 → Set I) (joint : Set I)
    (c : (i : Fin 6) → Set ((j : center i) → X j))
    (d : (i : Fin 6) → Set ((j : star i) → X j)) (g : Set ((j : joint) → X j))
    (ε : ℝ)
    (ha : ∀ i, MeasurableSet (a i)) (hc : ∀ i, MeasurableSet (c i))
    (hd : ∀ i, MeasurableSet (d i)) (hg : MeasurableSet g)
    (sc : ∀ i, Disjoint (star i) (center i)) (sj : ∀ i, Disjoint (star i) joint)
    (inside : ∀ i, cylinder joint g ⊆ cylinder (center i) (c i))
    (positive : 0 < (Measure.infinitePi P).real (cylinder joint g))
    (dense : ∀ i, 11 / 12 * (Measure.infinitePi P).real (cylinder (center i) (c i)) <
      (Measure.infinitePi P).real (a i ∩ cylinder (center i) (c i)))
    (loss : ∀ i, (Measure.infinitePi P).real
      ((a i ∩ cylinder (center i) (c i)) \ cylinder (star i) (d i)) ≤ ε)
    (gain : ∀ i, (Measure.infinitePi P).real
      ((cylinder (star i) (d i) ∩ cylinder (center i) (c i)) \ a i) ≤ ε)
    (accuracy : 48 * ε ≤ (Measure.infinitePi P).real (cylinder joint g)) :
    0 < (Measure.infinitePi P).real (cylinder joint g ∩ ⋂ i, a i) :=
  W868.ResidualMeasure.sixfold_positive_of_approximations (Measure.infinitePi P) a
    (fun i => cylinder (center i) (c i)) (fun i => cylinder (star i) (d i))
    (fun i => (Measure.infinitePi P).real (cylinder (star i) (d i))) ε
    (measurable_cylinder joint hg) ha inside positive dense loss gain accuracy
    (fun i => disjoint_cylinders P _ _ (sc i) (hd i) (hc i))
    (fun i => disjoint_cylinders P _ _ (sj i) (hd i) hg)

end W868.ResidualProduct

#print axioms W868.ResidualProduct.measurable_cylinder
#print axioms W868.ResidualProduct.disjoint_cylinders
#print axioms W868.ResidualProduct.sixfold_cylinders
