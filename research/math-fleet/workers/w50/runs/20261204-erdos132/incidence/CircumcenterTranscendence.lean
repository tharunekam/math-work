import GeneratedSubfieldRank
import CircumcenterField

namespace Erdos132.CircumcenterTranscendence

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.CircumcenterField (values)
open Erdos132.PopularCircumcenters (centers popular)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- The transcendence degree of the field of all Cartesian coordinates. -/
noncomputable def dimension (A : Finset Plane) : ℕ :=
  (Algebra.trdeg ℚ (Subfield.closure (values A : Set ℝ))).toNat

/-- Each four sites of popular degree at least three cost at least two
possible independent Cartesian coordinates. -/
theorem dimension_loss (A : Finset Plane) :
    2*dimension A + (centers A (popular A)).card ≤ 4*A.card := by
  obtain ⟨E,_,cost,scalar,field_eq⟩ := CircumcenterField.coordinate_field A
  have rank : dimension A ≤ (values (A \ E)).card := by
    have same : dimension A = (Algebra.trdeg ℚ (Subfield.closure (values (A \ E) : Set ℝ))).toNat :=
      congrArg (fun K : Subfield ℝ => (Algebra.trdeg ℚ K).toNat) field_eq
    rw [same]
    simpa only [Cardinal.toNat_natCast] using
      Cardinal.toNat_le_toNat (finite_generators (values (A \ E))) (by simp)
  omega

/-- A quantitative lower bound on rare distances in terms of the number
of algebraically independent real coordinates, for every configuration. -/
theorem size_bound (A : Finset Plane) :
    A.card ≤ (2*(rareDistances A).card+1)*(4*A.card - 2*dimension A + 1) := by
  have loss := dimension_loss A
  exact (PopularCircumcenters.size_bound A).trans (Nat.mul_le_mul_left _ (by omega))

end Erdos132.CircumcenterTranscendence
#print axioms Erdos132.CircumcenterTranscendence.dimension_loss
#print axioms Erdos132.CircumcenterTranscendence.size_bound
