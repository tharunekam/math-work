import AllOrientedPhysicalModels
import MixedDifferenceFaces

namespace OMA.OriginalMultiaffine
open Finset
open scoped BigOperators

/-- Carry both endpoint outputs under the same lower-dimensional model index. The resulting list grows by the joint label count only once. -/
theorem actual_marked_paired_face_list {K I L : Type*} [Field K] [Fintype I] [Fintype L] [DecidableEq I]
    {J : I → Type*} [∀ i, Fintype (J i)]
    (axis : ∀ i, J i ↪ Option I) (count : I → ℕ)
    (faceModel : ∀ i, Fin (count i) → Finset (J i) → K)
    (leftModel rightModel : L → Finset I → K)
    (F : (I → K) → K → K) (anchor : I → K) (s t : K) (distinct : t ≠ s)
    (D : Set ((I → K) × K))
    (row : ∀ y ∈ D, ∃ c m : K,
      MixedDifferenceFaces.mixed F anchor y.1 y.2 = c+y.2*m ∧
      MixedDifferenceFaces.mixed F anchor y.1 s = c+s*m ∧
      MixedDifferenceFaces.mixed F anchor y.1 t = c+t*m)
    (faces : ∀ y ∈ D, ∀ i, ∃ a : Fin (count i),
      evaluate (faceModel i a) (fun j => (axis i j).elim y.2 y.1) =
        MixedDifferenceFaces.face F anchor y.1 y.2 i)
    (both : ∀ y ∈ D, ∃ l : L,
      evaluate (leftModel l) y.1 = MixedDifferenceFaces.mixed F anchor y.1 s ∧
      evaluate (rightModel l) y.1 = MixedDifferenceFaces.mixed F anchor y.1 t) :
    let A := ((i : I) → Fin (count i)) × L
    Fintype.card A = (∏ i, count i)*Fintype.card L ∧
      ∃ model : A → Finset (Option I) → K, ∀ y ∈ D, ∃ a : A,
        evaluate (model a) (fun j => j.elim y.2 y.1) = F y.1 y.2 := by
  classical
  intro A
  refine ⟨by simp [A, Fintype.card_pi], ?_⟩
  let hor : I ↪ Option I := ⟨some, fun _ _ e => Option.some.inj e⟩
  have missing (j : I) : hor j ≠ none := by simp [hor]
  choose model formula using fun a : A =>
    assemble_all_oriented_faces axis (fun i => faceModel i (a.1 i))
      hor none missing (leftModel a.2) (rightModel a.2) s t
  refine ⟨model, ?_⟩
  intro y hy
  choose c hc using faces y hy
  obtain ⟨l, hl, hr⟩ := both y hy
  obtain ⟨b, m, here, hs, ht⟩ := row y hy
  let a : A := ⟨c, l⟩
  let coordinates (j : Option I) := j.elim y.2 y.1
  have forms := formula a coordinates
  change evaluate (model a) coordinates =
    (∑ i, evaluate (faceModel i (c i)) (fun j => (axis i j).elim y.2 y.1)) +
    (t-y.2)/(t-s)*evaluate (leftModel l) y.1 +
    (y.2-s)/(t-s)*evaluate (rightModel l) y.1 at forms
  have faithful := MixedDifferenceFaces.reconstruct_two_heights F anchor y.1
    y.2 s t distinct b m here hs ht
  refine ⟨a, ?_⟩
  rw [hl, hr] at forms
  simp only [hc] at forms
  simpa only [smul_eq_mul] using forms.trans faithful.symm

/-- On the original marked sites, assemble *all* transverse face and
anchor alternatives into one finite family of genuine physical models.
A mark may use different alternatives in every orientation. Its selected
model still equals the actual output of the original function. -/
theorem actual_marked_face_list {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    {J : I → Type*} [∀ i, Fintype (J i)]
    (axis : ∀ i, J i ↪ Option I) (count : I → ℕ) (N₁ N₂ : ℕ)
    (faceModel : ∀ i, Fin (count i) → Finset (J i) → K)
    (leftModel : Fin N₁ → Finset I → K) (rightModel : Fin N₂ → Finset I → K)
    (F : (I → K) → K → K) (anchor : I → K) (s t : K) (distinct : t ≠ s)
    (D : Set ((I → K) × K))
    (row : ∀ y ∈ D, ∃ c m : K,
      MixedDifferenceFaces.mixed F anchor y.1 y.2 = c+y.2*m ∧
      MixedDifferenceFaces.mixed F anchor y.1 s = c+s*m ∧
      MixedDifferenceFaces.mixed F anchor y.1 t = c+t*m)
    (faces : ∀ y ∈ D, ∀ i, ∃ a : Fin (count i),
      evaluate (faceModel i a) (fun j => (axis i j).elim y.2 y.1) =
        MixedDifferenceFaces.face F anchor y.1 y.2 i)
    (left : ∀ y ∈ D, ∃ l : Fin N₁,
      evaluate (leftModel l) y.1 = MixedDifferenceFaces.mixed F anchor y.1 s)
    (right : ∀ y ∈ D, ∃ r : Fin N₂,
      evaluate (rightModel r) y.1 = MixedDifferenceFaces.mixed F anchor y.1 t) :
    let A := ((i : I) → Fin (count i)) × (Fin N₁ × Fin N₂)
    Fintype.card A = (∏ i, count i)*(N₁*N₂) ∧
      ∃ model : A → Finset (Option I) → K, ∀ y ∈ D, ∃ a : A,
        evaluate (model a) (fun j => j.elim y.2 y.1) = F y.1 y.2 := by
  classical
  have joint := actual_marked_paired_face_list axis count faceModel
    (fun k : Fin N₁ × Fin N₂ => leftModel k.1) (fun k => rightModel k.2)
    F anchor s t distinct D row faces (fun y hy => by
      obtain ⟨l, hl⟩ := left y hy
      obtain ⟨r, hr⟩ := right y hy
      exact ⟨⟨l,r⟩, hl, hr⟩)
  simpa only [Fintype.card_prod, Fintype.card_fin] using joint

end OMA.OriginalMultiaffine
