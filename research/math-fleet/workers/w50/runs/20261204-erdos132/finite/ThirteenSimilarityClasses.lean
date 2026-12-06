import ThirteenUnlabelledRigidity
import ThirteenOrbitIdentification

namespace Erdos132.ThirteenSimilarityClasses

open Erdos132.ThirteenCuts (Vertex)
open Erdos132.ThirteenWordOrbit (representative)
open Erdos132.ExtensionCensus (Plane)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ReindexedPattern (Matches edge)
open Erdos132.CircleChordProgressions (sq_mul sq_pos)
open Erdos132.CyclicRimGeometry (complex complex_injective distance_coordinates)
open Erdos132.ThirteenUnlabelledRigidity (sites SimilarSets)

private theorem orientation_sq {ρ : ℂ →+* ℂ} (which : ρ=RingHom.id ℂ ∨ ρ=starRingEnd ℂ)
    (z : ℂ) : Erdos132.CircleChordProgressions.sq (ρ z)=Erdos132.CircleChordProgressions.sq z := by
  rcases which with rfl|rfl
  · rfl
  · change z.re^2+(-z.im)^2=z.re^2+z.im^2
    ring

private theorem squared_injective {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (e : a^2=b^2) : a=b := by
  simpa only [Real.sqrt_sq ha,Real.sqrt_sq hb] using congrArg Real.sqrt e

/-- A similarity of the two actual site sets gives a single permutation
preserving every edge-colour equality, even if the colours themselves are renamed. -/
theorem matches_of_similar {w v : ℕ} (f g : Vertex ↪ Plane)
    (pf : ∀ e h : Edge, code w e=code w h ↔ radius f e=radius f h)
    (pg : ∀ e h : Edge, code v e=code v h ↔ radius g e=radius g h)
    (similar : SimilarSets (sites f) (sites g)) :
    ∃ σ : Equiv.Perm Vertex, Matches w v σ := by
  classical
  obtain ⟨ρ,C,B,orientation,nonzero,sets⟩ := similar
  have other (i : Vertex) : ∃ j, complex (f i) = C+B*ρ (complex (g j)) := by
    have hi : complex (f i) ∈ sites f := ⟨i,rfl⟩
    rw [sets] at hi
    obtain ⟨z,⟨j,rfl⟩,eq⟩ := hi
    exact ⟨j,eq.symm⟩
  let h (i : Vertex) := Classical.choose (other i)
  have point (i : Vertex) : complex (f i)=C+B*ρ (complex (g (h i))) := Classical.choose_spec (other i)
  have inj : Function.Injective h := by
    intro i j equal
    apply f.injective
    apply complex_injective
    rw [point i,point j,equal]
  let σ : Equiv.Perm Vertex := Equiv.ofBijective h ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have metric (i j : Vertex) :
      (dist (f i) (f j))^2 = Erdos132.CircleChordProgressions.sq B*(dist (g (σ i)) (g (σ j)))^2 := by
    have diff : complex (f i)-complex (f j) = B*ρ (complex (g (σ i))-complex (g (σ j))) := by
      change complex (f i)-complex (f j)=B*ρ (complex (g (h i))-complex (g (h j)))
      rw [point i,point j,map_sub]
      ring
    rw [←distance_coordinates,←distance_coordinates,diff,sq_mul,orientation_sq orientation]
  have lengths (e : Edge) :
      (radius f e)^2 = Erdos132.CircleChordProgressions.sq B*(radius (σ.toEmbedding.trans g) e)^2 := metric e.val.1 e.val.2
  have positive := sq_pos nonzero
  refine ⟨σ,?_⟩
  intro e d
  rw [pf e d,pg (edge σ e) (edge σ d),
    ←Erdos132.ReindexedPattern.measure σ g e,←Erdos132.ReindexedPattern.measure σ g d]
  constructor
  · intro eq
    apply squared_injective dist_nonneg dist_nonneg
    apply mul_left_cancel₀ positive.ne'
    rw [←lengths,←lengths,eq]
  · intro eq
    apply squared_injective dist_nonneg dist_nonneg
    rw [lengths,lengths,eq]

/-- Equality of the catalogue index is exactly Euclidean similarity of any
two physical models. This identifies the graph classes with geometric classes. -/
theorem named_iff (i j : Fin 325) (f g : Vertex ↪ Plane)
    (pf : ∀ e h : Edge, code (representative i) e=code (representative i) h ↔ radius f e=radius f h)
    (pg : ∀ e h : Edge, code (representative j) e=code (representative j) h ↔ radius g e=radius g h) :
    i=j ↔ SimilarSets (sites f) (sites g) := by
  constructor
  · rintro rfl
    exact Erdos132.ThirteenUnlabelledRigidity.named i f g pf pg
  · intro similar
    obtain ⟨σ,matchWord⟩ := matches_of_similar f g pf pg similar
    exact Option.some.inj ((Erdos132.ThirteenOrbitIdentification.recover_of_matches matchWord).symm.trans
      (Erdos132.ThirteenFingerprint.recovered j))

end Erdos132.ThirteenSimilarityClasses
#print axioms Erdos132.ThirteenSimilarityClasses.matches_of_similar
#print axioms Erdos132.ThirteenSimilarityClasses.named_iff
