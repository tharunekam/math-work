import AdaptiveRace

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace WastlundGhostBoardRace

open WastlundExponentialMinimum WastlundAdaptiveRace

variable {R C : Type*} [Fintype R] [Fintype C]

abbrev Outside {A : Type*} (S : A → Prop) := {i : A // ¬ S i}

abbrev ordinary (A : Type*) [Fintype A] := Measure.pi (fun _ : A => expMeasure 1)

def columnView (U : R → Prop) [DecidablePred U] (p : ℝ × (R → ℝ)) :
    ((Subtype U) → ℝ) × (ℝ × (Outside U → ℝ)) :=
  (fun j => p.2 j.val, p.1, fun j => p.2 j.val)

theorem swapFirst {A B D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (τ : Measure D) [SFinite μ] [SFinite ν] [SFinite τ] :
    MeasurePreserving (fun p : A × B × D => (p.2.1,p.1,p.2.2))
      (μ.prod (ν.prod τ)) (ν.prod (μ.prod τ)) := by
  have h₁ := MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ ν τ)
  have h₂ := (Measure.measurePreserving_swap (μ := μ) (ν := ν)).prod (MeasurePreserving.id τ)
  exact (measurePreserving_prodAssoc ν μ τ).comp (h₂.comp h₁)

theorem splitColumn (U : R → Prop) [DecidablePred U] (a : ℝ) (ha : 0 < a) :
    MeasurePreserving (columnView U) (raceLaw a (fun _ : R => 1))
      ((ordinary (Subtype U)).prod (raceLaw a (fun _ : Outside U => 1))) := by
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have h := measurePreserving_piEquivPiSubtypeProd (α := fun _ : R => ℝ)
    (fun _ => expMeasure (1:ℝ)) U
  exact (swapFirst (expMeasure a) (ordinary (Subtype U)) (ordinary (Outside U))).comp
    ((MeasurePreserving.id _).prod h)

abbrev Background (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] :=
  ((Subtype G) → ℝ × (R → ℝ)) × (Outside G → ((Subtype U) → ℝ))

def reveal (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (v : Board R C) :
    Background U G × Board (Outside U) (Outside G) :=
  ((fun j => v j.val, fun j i => (v j.val).2 i.val),
    fun j => ((v j.val).1,fun i => (v j.val).2 i.val))

abbrev backgroundLaw (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (a : ℝ) : Measure (Background U G) :=
  (boardLaw (Subtype G) a (fun _ : R => 1)).prod (Measure.pi fun _ : Outside G => ordinary (Subtype U))

/-- In the original augmented exponential board, all hidden clocks in eligible
columns split from the previously occupied rows and the ineligible columns. -/
theorem splitBoard (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] (a : ℝ) (ha : 0 < a) :
    MeasurePreserving (reveal U G)
      (boardLaw C a (fun _ : R => 1))
      ((backgroundLaw U G a).prod (boardLaw (Outside G) a (fun _ : Outside U => 1))) := by
  letI : IsProbabilityMeasure (expMeasure (1:ℝ)) := isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  let μ := raceLaw a (fun _ : R => 1)
  let ν := raceLaw a (fun _ : Outside U => 1)
  have hG := measurePreserving_piEquivPiSubtypeProd (α := fun _ : C => ℝ × (R → ℝ))
    (fun _ => μ) G
  have hU := measurePreserving_pi (fun _ : Outside G => μ)
    (fun _ => (ordinary (Subtype U)).prod ν) (fun _ => splitColumn U a ha)
  have hp := measurePreserving_arrowProdEquivProdArrow ((Subtype U) → ℝ) (ℝ × (Outside U → ℝ))
    (Outside G) (fun _ => ordinary (Subtype U)) (fun _ => ν)
  have ht := (MeasurePreserving.id (Measure.pi fun _ : (Subtype G) => μ)).prod (hp.comp hU)
  have ha' := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc (Measure.pi fun _ : (Subtype G) => μ)
      (Measure.pi fun _ : Outside G => ordinary (Subtype U)) (Measure.pi fun _ : Outside G => ν))
  exact ha'.comp (ht.comp hG)


theorem selectedOriginal (U : R → Prop) [DecidablePred U] (G : C → Prop) [DecidablePred G] [MeasurableSpace (Outside G)]
    [MeasurableSingletonClass (Outside G)] (a : ℝ) (ha : 0 < a)
    (select : Background U G × (Outside G → ℝ) → Outside G) (hs : Measurable select)
    (A : Set (Background U G × (Outside G → ℝ))) (hA : MeasurableSet A) :
    boardLaw C a (fun _ : R => 1)
      {v | let p := reveal U G v
           (p.1, observations p.2) ∈ A ∧ wins (select (p.1, observations p.2)) p.2} =
      ENNReal.ofReal (a/(a+Fintype.card (Outside U))) *
      boardLaw C a (fun _ : R => 1)
        {v | let p := reveal U G v
             (p.1, observations p.2) ∈ A} := by
  classical
  let O (p : Background U G × Board (Outside U) (Outside G)) := (p.1, observations p.2)
  have hm : Measurable O := measurable_fst.prodMk (measurableObs.comp measurable_snd)
  let W := {p : Background U G × Board (Outside U) (Outside G) | wins (select (O p)) p.2}
  have hw : MeasurableSet W := by
    have e : W = ⋃ c : Outside G, ((select ∘ O) ⁻¹' {c}) ∩ {p | wins c p.2} := by
      ext q
      simp [W]
    rw [e]
    exact MeasurableSet.iUnion fun c =>
      (((hs.comp hm) (measurableSet_singleton c)).inter ((measurableWin c).preimage measurable_snd))
  let M := boardLaw C a (fun _ : R => 1)
  let N := (backgroundLaw U G a).prod (boardLaw (Outside G) a (fun _ : Outside U => 1))
  have mapLaw : M.map (reveal U G) = N := (splitBoard U G a ha).map_eq
  have move (S : Set _) (hS : MeasurableSet S) : M (reveal U G ⁻¹' S) = N S := by
    rw [← mapLaw, Measure.map_apply (splitBoard U G a ha).measurable hS]
  change M (reveal U G ⁻¹' (O ⁻¹' A ∩ W)) = _ * M (reveal U G ⁻¹' (O ⁻¹' A))
  rw [move _ ((hm hA).inter hw), move _ (hm hA)]
  change N {p | (p.1, observations p.2) ∈ A ∧ wins (select (p.1, observations p.2)) p.2} =
    _ * N {p | (p.1, observations p.2) ∈ A}
  simpa [N] using selectedWinner (backgroundLaw U G a) a ha (fun _ : Outside U => (1:ℝ))
    (fun _ => zero_lt_one) select hs A hA

end WastlundGhostBoardRace
