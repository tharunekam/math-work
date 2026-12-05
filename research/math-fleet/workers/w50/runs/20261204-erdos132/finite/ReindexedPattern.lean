import EqualityPattern

namespace Erdos132.ReindexedPattern

open Finset
open Erdos132.ThirteenCuts (Vertex)
open Erdos132.PackedTriangle (Edge)
open Erdos132.EqualityPattern (code radius)
open Erdos132.ExtensionCensus (Plane rareCount)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Rename the two endpoints and restore increasing order. -/
def edge (σ : Equiv.Perm Vertex) (e : Edge) : Edge :=
  if h : σ e.val.1 < σ e.val.2 then ⟨(σ e.val.1, σ e.val.2),h⟩
  else ⟨(σ e.val.2, σ e.val.1),
    lt_of_le_of_ne (le_of_not_gt h) (fun eq => e.property.ne (σ.injective eq.symm))⟩

/-- A finite certificate only compares which pairs have equal octal digits.
The representative and the measured word may use different colour names. -/
def Matches (representative measured : ℕ) (σ : Equiv.Perm Vertex) : Prop :=
  ∀ e g : Edge, code representative e = code representative g ↔
    code measured (edge σ e) = code measured (edge σ g)

theorem measure (σ : Equiv.Perm Vertex) (f : Vertex ↪ Plane) (e : Edge) :
    radius (σ.toEmbedding.trans f) e = radius f (edge σ e) := by
  unfold edge
  by_cases h : σ e.val.1 < σ e.val.2
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h]
    exact dist_comm _ _

theorem same_sites (σ : Equiv.Perm Vertex) (f : Vertex ↪ Plane) :
    univ.map (σ.toEmbedding.trans f) = univ.map f := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨i,_,eq⟩ := mem_map.mp h
    exact mem_map.mpr ⟨σ i,mem_univ _,eq⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact mem_map.mpr ⟨σ.symm i,mem_univ _,congrArg f (σ.apply_symm_apply i)⟩

theorem reindexed {representative measured : ℕ} (σ : Equiv.Perm Vertex)
    (certificate : Matches representative measured σ) (f : Vertex ↪ Plane)
    (physical : ∀ e g : Edge, code measured e = code measured g ↔ radius f e = radius f g) :
    ∀ e g : Edge, code representative e = code representative g ↔
      radius (σ.toEmbedding.trans f) e = radius (σ.toEmbedding.trans f) g := by
  intro e g
  rw [measure,measure]
  exact (certificate e g).trans (physical _ _)

/-- The physical comparison and the finite graph-isomorphism certificate
need no specified real palette, chosen representatives for its colours, or
fixed enumeration of the original point set. -/
theorem three_rare {representative measured k : ℕ} (σ : Equiv.Perm Vertex)
    (certificate : Matches representative measured σ) (f : Vertex ↪ Plane)
    (physical : ∀ e g : Edge, code measured e = code measured g ↔ radius f e = radius f g)
    (checked : 3 ≤ rareCount 13 k representative) :
    3 ≤ (rareDistances (univ.map f)).card := by
  have bound := Erdos132.EqualityPattern.three_rare (σ.toEmbedding.trans f)
    (reindexed σ certificate f physical) checked
  simpa only [same_sites] using bound

end Erdos132.ReindexedPattern
#print axioms Erdos132.ReindexedPattern.measure
#print axioms Erdos132.ReindexedPattern.same_sites
#print axioms Erdos132.ReindexedPattern.reindexed
#print axioms Erdos132.ReindexedPattern.three_rare
