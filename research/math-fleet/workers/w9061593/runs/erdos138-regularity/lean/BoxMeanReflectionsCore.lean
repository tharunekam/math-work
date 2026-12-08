import BoxVertexReflectionCore

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators ComplexConjugate

noncomputable def endpointBoxAverage {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin m → Bool) → (Fin m → X) → ℂ) : ℂ :=
  𝔼 e : (Fin m → X) × (Fin m → X), boxVertexProduct F e.1 e.2

private def splitEndpointPair (X : Type*) (m : ℕ) :
    ((Fin m → X)×(Fin m → X)) × (X×X) ≃ (Fin (m+1) → X)×(Fin (m+1) → X) where
  toFun z := (Fin.cons z.2.1 z.1.1,Fin.cons z.2.2 z.1.2)
  invFun z := ((Fin.tail z.1,Fin.tail z.2),(z.1 0,z.2 0))
  left_inv := by rintro ⟨⟨l,r⟩,a,b⟩; simp
  right_inv := by rintro ⟨l,r⟩; simp

private theorem complex_pair_expect {A B : Type*} [Fintype A] [Fintype B] (F : A → B → ℂ) :
    (𝔼 t : A×B, F t.1 t.2)=𝔼 a : A, 𝔼 b : B, F a b := by
  simpa only [Finset.univ_product_univ] using
    Finset.expect_product (univ : Finset A) (univ : Finset B) (fun z : A×B => F z.1 z.2)

theorem split_endpoint_mean {X : Type*} [Fintype X] {m : ℕ}
    (F : ((Fin (m+1) → X)×(Fin (m+1) → X)) → ℂ) :
    (𝔼 z, F z)=𝔼 e : (Fin m → X)×(Fin m → X), 𝔼 a : X, 𝔼 b : X,
      F (Fin.cons a e.1,Fin.cons b e.2) := by
  let E := splitEndpointPair X m
  calc
    _ = 𝔼 u : ((Fin m → X)×(Fin m → X))×(X×X), F (E u) :=
      (Fintype.expect_equiv E _ _ (fun _ => rfl)).symm
    _ = 𝔼 e : (Fin m → X)×(Fin m → X), 𝔼 ab : X×X, F (E (e,ab)) :=
      complex_pair_expect _
    _ = _ := by
      apply Finset.expect_congr rfl
      intro e _
      exact complex_pair_expect _

noncomputable def conditionedFace {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) (bit : Bool)
    (e : (Fin m → X)×(Fin m → X)) : ℂ :=
  𝔼 a : X, boxVertexProduct (fixedHeadFunctions F bit a) e.1 e.2

theorem average_conditioned_faces {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) :
    endpointBoxAverage F=𝔼 e : (Fin m → X)×(Fin m → X),
      conj (conditionedFace F false e)*conditionedFace F true e := by
  rw [endpointBoxAverage,split_endpoint_mean]
  apply Finset.expect_congr rfl
  intro e _
  simp_rw [product_head_faces]
  dsimp only [conditionedFace]
  rw [map_expect,Fintype.expect_mul_expect]

def reflectHead {X : Type*} {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) (bit : Bool) :
    (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ :=
  fun label => F (Fin.cons bit (Fin.tail label))

private theorem conditioned_reflect {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) (b d : Bool) (e : (Fin m → X)×(Fin m → X)) :
    conditionedFace (reflectHead F b) d e=conditionedFace F b e := by
  simp [conditionedFace,fixedHeadFunctions,reflectHead]

/-- Each reflected box has a real, nonnegative mean, equal to the
conditional second moment of its underlying face. -/
theorem reflected_energy {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) (bit : Bool) :
    endpointBoxAverage (reflectHead F bit) =
      ((𝔼 e : (Fin m → X)×(Fin m → X), Complex.normSq (conditionedFace F bit e)):ℂ) := by
  rw [average_conditioned_faces,Complex.ofReal_expect]
  apply Finset.expect_congr rfl
  intro e _
  rw [conditioned_reflect,conditioned_reflect,Complex.normSq_eq_conj_mul_self]

/-- The absolute value of a mixed box average is at most the arithmetic
mean of its two one-coordinate reflections. -/
theorem box_two_reflections {X : Type*} [Fintype X] {m : ℕ}
    (F : (Fin (m+1) → Bool) → (Fin (m+1) → X) → ℂ) :
    ‖endpointBoxAverage F‖ ≤ ((endpointBoxAverage (reflectHead F false)).re+
      (endpointBoxAverage (reflectHead F true)).re)/2 := by
  rw [average_conditioned_faces,reflected_energy,reflected_energy]
  simpa only [Complex.ofReal_re] using conditional_box_reflection (conditionedFace F false) (conditionedFace F true)

end E138Regularity.Higher
