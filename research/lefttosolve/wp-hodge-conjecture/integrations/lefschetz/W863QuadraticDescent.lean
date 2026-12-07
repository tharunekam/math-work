import W863QuadraticLift

/-! Galois descent for a single filtration level over the quadratic algebra
with basis (1,t) and t² = 2. Conjugation sends t to -t. The normalized trace
recovers both rational coefficient vectors in any conjugation-stable level. -/

namespace W863QuadraticDescent

open W863QuadraticLift

def conjugate (z : Coordinates) : Coordinates := (z.1, -z.2)

def embed {ι : Type _} (x : ι → Rat) : ι → Coordinates := fun j => ofRat (x j)

def scale (a : Rat) (z : Coordinates) : Coordinates := (a * z.1, a * z.2)

/-- The first three conditions express stability under the two scalar generators
of the quadratic algebra and addition. The last condition is Galois invariance. -/
structure StableLevel {ι : Type _} (A : (ι → Coordinates) → Prop) : Prop where
  add_mem {x y} : A x → A y → A (fun j => add (x j) (y j))
  scale_mem (a : Rat) {x} : A x → A (fun j => scale a (x j))
  root_mem {x} : A x → A (fun j => timesRoot (x j))
  conjugate_mem {x} : A x → A (fun j => conjugate (x j))

private theorem half_twice (x : Rat) : (1 / 2 : Rat) * (2 * x) = x := by
  rw [← Rat.mul_assoc, Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0), Rat.one_mul]

private theorem half_double (x : Rat) : (1 / 2 : Rat) * (x + x) = x := by
  have h : (2 : Rat) * x = x + x := by
    rw [show (2 : Rat) = 1 + 1 from Rat.natCast_add 1 1, Rat.add_mul, Rat.one_mul]
  rw [← h, half_twice]

theorem normalized_trace (z : Coordinates) :
    scale (1 / 2) (add z (conjugate z)) = ofRat z.1 := by
  apply Prod.ext
  · exact half_double z.1
  · change (1 / 2 : Rat) * (z.2 + -z.2) = 0
    rw [Rat.add_neg_cancel, Rat.mul_zero]

theorem first_coefficient {ι : Type _} {A : (ι → Coordinates) → Prop}
    (hA : StableLevel A) {z} (hz : A z) : A (embed (fun j => (z j).1)) := by
  have h := hA.scale_mem (1 / 2) (hA.add_mem hz (hA.conjugate_mem hz))
  have e : (fun j => scale (1 / 2) (add (z j) (conjugate (z j)))) =
      embed (fun j => (z j).1) := funext (fun j => normalized_trace (z j))
  exact e ▸ h

theorem second_coefficient {ι : Type _} {A : (ι → Coordinates) → Prop}
    (hA : StableLevel A) {z} (hz : A z) : A (embed (fun j => (z j).2)) := by
  have h := hA.scale_mem (1 / 2) (first_coefficient hA (hA.root_mem hz))
  have e : (fun j => scale (1 / 2) (ofRat (timesRoot (z j)).1)) =
      embed (fun j => (z j).2) := by
    funext j
    apply Prod.ext
    · exact half_twice (z j).2
    · exact Rat.mul_zero _
  exact e ▸ h

theorem coefficients_iff {ι : Type _} {A : (ι → Coordinates) → Prop}
    (hA : StableLevel A) (z : ι → Coordinates) :
    A z ↔ A (embed (fun j => (z j).1)) ∧ A (embed (fun j => (z j).2)) := by
  refine ⟨fun hz => ⟨first_coefficient hA hz, second_coefficient hA hz⟩, ?_⟩
  rintro ⟨h₀, h₁⟩
  have h := hA.add_mem h₀ (hA.root_mem h₁)
  have e : (fun j => add (ofRat (z j).1) (timesRoot (ofRat (z j).2))) = z := by
    funext j
    apply Prod.ext
    · change (z j).1 + 2 * 0 = (z j).1
      rw [Rat.mul_zero, Rat.add_zero]
    · exact Rat.zero_add _
  exact e ▸ h

/-- Extend a map on rational coordinate vectors by applying it to each
coefficient. For a rational linear map this is its quadratic scalar extension. -/
def extend {ι κ : Type _} (p : (ι → Rat) → (κ → Rat)) (z : ι → Coordinates) :
    κ → Coordinates := fun j => (p (fun i => (z i).1) j, p (fun i => (z i).2) j)

/-- Every rational target vector with a filtered quadratic lift has a rational
filtered lift when the source level is stable under quadratic conjugation. -/
theorem rational_lift_of_extended_lift {ι κ : Type _} {A : (ι → Coordinates) → Prop}
    (hA : StableLevel A) (p : (ι → Rat) → (κ → Rat)) (w : κ → Rat)
    (lift : ∃ z, A z ∧ extend p z = embed w) :
    ∃ x, A (embed x) ∧ p x = w := by
  obtain ⟨z, hz, he⟩ := lift
  refine ⟨fun j => (z j).1, first_coefficient hA hz, ?_⟩
  exact funext (fun j => congrArg Prod.fst (congrFun he j))

/-- The graph counterexample fails exactly the conjugation test at (1,t). -/
theorem graph_not_conjugation_stable :
    ¬ ∀ p : Coordinates × Coordinates, inGraph p → inGraph (conjugate p.1, conjugate p.2) := by
  intro stable
  have h := stable (ofRat 1, timesRoot (ofRat 1)) rfl
  have h₁ : -(1 : Rat) = 1 := congrArg Prod.snd h
  have hn : (-1 : Int) = 1 := congrArg Rat.num h₁
  exact (by decide : (-1 : Int) ≠ 1) hn

end W863QuadraticDescent
