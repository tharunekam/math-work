module
public import W868Draft.ActualShadowCounts
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section
set_option autoImplicit false

namespace W868.NineteenFaces
open Finset
universe u
variable {L : Type u} [DecidableEq L] [Fintype L]

/-- Ordinary graph version. The vertex set S supports the graph's edges. Its
edges cover every selected face and each is contained in a selected face. -/
theorem graph_as_shadow (G : SimpleGraph L) [DecidableRel G.Adj]
    (F : Finset (Finset L)) (S : Finset L)
    (faces : ∀ f ∈ F, f.card = 3)
    (supported : ∀ e ∈ G.edgeFinset, e.toFinset ⊆ S ∧ ∃ f ∈ F, e.toFinset ⊆ f)
    (hit : ∀ f ∈ F, ∃ e ∈ G.edgeFinset, e.toFinset ⊆ f)
    (degree : ∀ x ∈ S, 3 ≤ G.degree x) :
    ∃ K : Finset (Finset L), TriangleShadow F S K ∧ K.card = G.edgeFinset.card := by
  classical
  let K := G.edgeFinset.image (fun e => e.toFinset)
  have inj : Function.Injective (fun e : Sym2 L => e.toFinset) := by
    intro a b eq
    change a.toFinset = b.toFinset at eq
    apply Sym2.ext
    intro x
    calc
      x ∈ a ↔ x ∈ a.toFinset := Sym2.mem_toFinset.symm
      _ ↔ x ∈ b.toFinset := by rw [eq]
      _ ↔ x ∈ b := Sym2.mem_toFinset
  have cardImage (t : Finset (Sym2 L)) : (t.image (fun e => e.toFinset)).card = t.card :=
    Finset.card_image_of_injective _ inj
  have graph : TriangleShadow F S K := by
    constructor
    · exact faces
    · intro p hp
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨G.card_toFinset_mem_edgeFinset ⟨e,he⟩, supported e he⟩
    · intro f hf
      obtain ⟨e,he,ef⟩ := hit f hf
      exact ⟨e.toFinset,Finset.mem_image.mpr ⟨e,he,rfl⟩,ef⟩
    · intro x hx
      have shadow : K.filter (fun p => x ∈ p) = (G.incidenceFinset x).image (fun e => e.toFinset) := by
        ext p
        rw [G.incidenceFinset_eq_filter]
        constructor
        · intro hp
          obtain ⟨pk,xp⟩ := Finset.mem_filter.mp hp
          obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp pk
          exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,Sym2.mem_toFinset.mp xp⟩,rfl⟩
        · intro hp
          obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
          obtain ⟨ge,xe⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,ge,rfl⟩,Sym2.mem_toFinset.mpr xe⟩
      rw [shadow,cardImage,G.card_incidenceFinset_eq_degree]
      exact degree x hx
  exact ⟨K,graph,cardImage G.edgeFinset⟩

theorem graph_shadow_face_bound (G : SimpleGraph L) [DecidableRel G.Adj]
    (F : Finset (Finset L)) (S : Finset L)
    (faces : ∀ f ∈ F, f.card = 3)
    (supported : ∀ e ∈ G.edgeFinset, e.toFinset ⊆ S ∧ ∃ f ∈ F, e.toFinset ⊆ f)
    (hit : ∀ f ∈ F, ∃ e ∈ G.edgeFinset, e.toFinset ⊆ f)
    (degree : ∀ x ∈ S, 3 ≤ G.degree x)
    (ky : 5*S.card ≤ 3*G.edgeFinset.card+2) :
    7*(F.biUnion id).card ≤ 12*F.card+2 := by
  obtain ⟨K,shadow,card⟩ := graph_as_shadow G F S faces supported hit degree
  exact actual_face_bound shadow (by rwa [card])

theorem graph_thirty_one_profiles (G : SimpleGraph L) [DecidableRel G.Adj]
    (F : Finset (Finset L)) (S : Finset L)
    (faces : ∀ f ∈ F, f.card = 3)
    (supported : ∀ e ∈ G.edgeFinset, e.toFinset ⊆ S ∧ ∃ f ∈ F, e.toFinset ⊆ f)
    (hit : ∀ f ∈ F, ∃ e ∈ G.edgeFinset, e.toFinset ⊆ f)
    (degree : ∀ x ∈ S, 3 ≤ G.degree x)
    (ky : 5*S.card ≤ 3*G.edgeFinset.card+2)
    (edges : (F.biUnion id).card = 31) (count : F.card ≤ 18) :
    let A := F.filter fun f => (f ∩ S).card = 2
    let B := F \ A
    (A.card = 8 ∧ B.card = 10 ∧ S.card = 23 ∧ G.edgeFinset.card = 38) ∨
    (A.card = 9 ∧ B.card = 9 ∧ S.card = 22 ∧ G.edgeFinset.card = 36) := by
  obtain ⟨K,shadow,card⟩ := graph_as_shadow G F S faces supported hit degree
  have result := actual_thirty_one_profiles shadow (by rwa [card]) edges count
  simpa only [card] using result

end W868.NineteenFaces
#print axioms W868.NineteenFaces.graph_as_shadow
#print axioms W868.NineteenFaces.graph_shadow_face_bound
#print axioms W868.NineteenFaces.graph_thirty_one_profiles
