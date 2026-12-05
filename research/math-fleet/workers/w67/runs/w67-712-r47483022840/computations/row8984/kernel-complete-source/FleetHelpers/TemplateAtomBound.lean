import FleetHelpers.TournamentUpper

noncomputable section
namespace FleetHelpers.TemplateAtomBound
open scoped BigOperators
open FleetHelpers.TournamentPattern
variable {I : Type*} [Fintype I]

def free (E : I → I → I → Prop) : Prop :=
  ∀ i j k l, ¬(E i j k ∧ E i j l ∧ E i k l ∧ E j k l)

def rpair (E : I → I → I → Prop) (i j : I) := E i i j
def entry (E : I → I → I → Prop) (i j k : I) : ℝ := flag (E i j k)

omit [Fintype I] in
theorem rpair_asymm (E : I → I → I → Prop)
    (s12 : ∀ i j k, E i j k ↔ E j i k) (s23 : ∀ i j k, E i j k ↔ E i k j)
    (hf : free E) {i j : I} (a : rpair E i j) : ¬rpair E j i := by
  intro b
  have h := (s23 j j i).mp b
  have h' := (s12 j i j).mp h
  exact hf i i j j ⟨a,a,h',h'⟩

omit [Fintype I] in
theorem cap (E : I → I → I → Prop)
    (_s12 : ∀ i j k, E i j k ↔ E j i k) (s23 : ∀ i j k, E i j k ↔ E i k j)
    (hf : free E) (i j k : I) :
    entry E i j k ≤ (1-flag (i=j))*(1-flag (i=k))-
      flag (rpair E i j)*flag (rpair E i k)+flag (i=j)*flag (rpair E i k)+
      flag (rpair E i j)*flag (i=k) := by
  classical
  have irr : ¬E i i i := fun h => hf i i i i ⟨h,h,h,h⟩
  have bound : entry E i j k ≤ 1 := by
    by_cases h : E i j k <;> simp [entry,flag,h]
  by_cases hj : i=j
  · subst j
    by_cases hk : i=k
    · subst k
      simp [entry,flag,rpair,irr]
    by_cases ho : E i i k <;> simp [entry,flag,rpair,irr,hk,ho]
  by_cases hk : i=k
  · subst k
    by_cases ho : E i i j
    · have h := (s23 i i j).mp ho
      simp [entry,flag,rpair,irr,hj,ho,h]
    · have h : ¬E i j i := fun h => ho ((s23 i j i).mp h)
      simp [entry,flag,rpair,irr,hj,ho,h]
  by_cases ho : E i i j
  · by_cases hp : E i i k
    · have h : ¬E i j k := fun h => hf i i j k ⟨ho,hp,h,h⟩
      simp [entry,flag,rpair,hj,hk,ho,hp,h]
    · simpa [flag,rpair,hj,hk,ho,hp] using bound
  · by_cases hp : E i i k <;> simpa [flag,rpair,hj,hk,ho,hp] using bound

/-- Any optimal profile exceeding the tetrahedron conjecture is diffuse.
The relation may have any number of colors and any number of missing pairs. -/
theorem diffuse_of_counterexample (E : I → I → I → Prop)
    (s12 : ∀ i j k, E i j k ↔ E j i k) (s23 : ∀ i j k, E i j k ↔ E i k j)
    (hf : free E) (x : I → ℝ) (nn : ∀ j, 0 ≤ x j) (mass : ∑ j, x j = 1)
    (maximal : ∀ y : I → ℝ, (∀ j, 0 ≤ y j) → (∑ j, y j)=1 →
      score (entry E) y ≤ score (entry E) x)
    (above : 5/9 < score (entry E) x) : ∀ i, x i < 1/3 := by
  intro i
  by_contra! heavy
  have positive : 0 < x i := by linarith
  have stat := FleetHelpers.SimplexStationarity.conditional_eq (entry E)
    (fun i j k => congrArg flag (propext (s12 i j k)))
    (fun i j k => congrArg flag (propext (s23 i j k))) x nn mass maximal i positive
  change slice (entry E) x i = score (entry E) x at stat
  have hslice := slice_le_of_cap (entry E) (rpair E) x nn mass i (cap E s12 s23 hf i)
  rw [stat] at hslice
  exact (not_lt_of_ge (FleetHelpers.TournamentWeights.heavy_bound heavy
    (out_le (rpair E) (rpair_asymm E s12 s23 hf) x nn mass i) hslice)) above

end FleetHelpers.TemplateAtomBound
