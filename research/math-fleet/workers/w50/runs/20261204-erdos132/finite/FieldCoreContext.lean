import PlanarGram
import OMAStatements.S_erdos_132

namespace Erdos132.FieldTables
open Finset
open Erdos132.PlanarGram (Plane)
open OMA.S_erdos_132 (pairMultiplicity)

noncomputable def physicalCore (n : Nat) (x : Nat → Plane) : Finset Plane := by
  classical
  exact (Finset.range n).image x

theorem mem_physicalCore {n : Nat} {x : Nat → Plane} {p : Plane} :
    p∈physicalCore n x ↔ ∃ i<n,x i=p := by
  classical
  simp [physicalCore]

def avoids (B : Finset Plane) (diameter : ℝ) : Prop :=
  ∀ a∈B,∀ b∈B,a≠b → dist a b≠diameter

def MaximalAvoiding (A B : Finset Plane) (diameter : ℝ) : Prop :=
  avoids B diameter ∧ ∀ C, B⊆C → C⊆A → avoids C diameter → C=B

/-- Every site outside an inclusion-maximal diameter-independent subset has an
actual diameter edge back into that subset. -/
theorem diameter_neighbour {A B : Finset Plane} {D : ℝ} (sub : B⊆A)
    (maximal : MaximalAvoiding A B D) {p : Plane} (hp : p∈A) (out : p∉B) :
    ∃ b∈B,dist p b=D := by
  classical
  by_contra! missing
  have extension : avoids (insert p B) D := by
    intro u hu v hv uv
    rcases Finset.mem_insert.mp hu with up|bu
    · rcases Finset.mem_insert.mp hv with vp|bv
      · exact (uv (up.trans vp.symm)).elim
      · simpa only [up] using missing v bv
    · rcases Finset.mem_insert.mp hv with vp|bv
      · simpa only [vp,dist_comm u p] using missing u bu
      · exact maximal.1 u bu v bv uv
  have eq := maximal.2 (insert p B) (Finset.subset_insert _ _)
    (Finset.insert_subset_iff.mpr ⟨hp,sub⟩) extension
  exact out (eq ▸ Finset.mem_insert_self p B)

/-- Geometric and frequency data before selecting a four-colour word. All
lengths are the original Euclidean distances. -/
structure ElevenCoreContext (A : Finset Plane) (n : Nat) (x : Nat → Plane) (R : Nat → ℝ) : Prop where
  size : A.card=11
  inSet : physicalCore n x⊆A
  distinct : ∀ i<n,∀ j<n,i≠j → x i≠x j
  maximal : MaximalAvoiding A (physicalCore n x) (R 4)
  nonneg : ∀ k≤4,0≤R k
  positive : ∀ k<4,0<R k
  injective : Function.Injective (fun k : Fin 4 => R k.val)
  top : ∀ k<4,R k<R 4
  measured : ∀ u∈A,∀ v∈A,u≠v → ∃ k≤4,dist u v=R k
  rare : pairMultiplicity A (R 4)≤7
  popular : ∀ k<4,12≤pairMultiplicity A (R k)

theorem ElevenCoreContext.square_injective {A n x R} (c : ElevenCoreContext A n x R) :
    Function.Injective (fun k : Fin 4 => (R k.val)^2) := by
  intro i j h
  exact c.injective ((sq_eq_sq₀ (c.positive i.val i.isLt).le (c.positive j.val j.isLt).le).mp h)

theorem ElevenCoreContext.square_positive {A n x R} (c : ElevenCoreContext A n x R) :
    ∀ k : Fin 4, 0<(R k.val)^2 := fun k => pow_pos (c.positive k.val k.isLt) _

end Erdos132.FieldTables
#print axioms Erdos132.FieldTables.mem_physicalCore
#print axioms Erdos132.FieldTables.diameter_neighbour
#print axioms Erdos132.FieldTables.ElevenCoreContext.square_injective
#print axioms Erdos132.FieldTables.ElevenCoreContext.square_positive
