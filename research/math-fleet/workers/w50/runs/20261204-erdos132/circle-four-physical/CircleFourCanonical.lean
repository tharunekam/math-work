import CircleFourPlane
import FrequencyBudget

namespace Erdos132.CircleFourMeasurements
open Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Using the actual canonical unordered pair multiplicities, every set
having at least three sites, of which at least two lie on the given
circle, satisfies this mixed rare-distance bound. -/
theorem canonical_rare (A B : Finset Plane) (sub : B⊆A) (o : Plane) (r : ℝ) (positive : 0<r)
    (circle : ∀b∈B,dist b o=r) (many : 2≤B.card) (size : 3≤A.card) :
    let F := (rareDistances A).card+A.card/2
    B.card^4*(occupied A o r).card≤5184*((distinctDistances B).card+1)^2*F^2 := by
  classical
  let F := (rareDistances A).card+A.card/2
  have budget : (distinctDistances A).card<F :=
    Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  exact (ambient A B sub o r positive circle many).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (show (distinctDistances A).card+1≤F by omega) 2))

/-- Distance labels of both palettes are realised within A, so the
global distinct-distance count is eliminated from the fourth-power bound. -/
theorem canonical_uniform (A B : Finset Plane) (sub : B⊆A) (o : Plane) (r : ℝ) (positive : 0<r)
    (circle : ∀b∈B,dist b o=r) (many : 2≤B.card) (size : 3≤A.card) :
    let F := (rareDistances A).card+A.card/2
    B.card^4*(occupied A o r).card≤5184*F^4 := by
  classical
  let F := (rareDistances A).card+A.card/2
  change _≤5184*F^4
  have incl : distinctDistances B⊆distinctDistances A := by
    intro d hd
    obtain ⟨e,he,eq⟩ := mem_image.mp hd
    obtain ⟨p,q,ne⟩ := mem_offDiag.mp he
    exact mem_image.mpr ⟨e,mem_offDiag.mpr ⟨sub p,sub q,ne⟩,eq⟩
  have budget : (distinctDistances A).card<F :=
    Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  have below := (card_le_card incl).trans_lt budget
  calc
    _≤5184*((distinctDistances B).card+1)^2*F^2 := canonical_rare A B sub o r positive circle many size
    _≤5184*F^2*F^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : (distinctDistances B).card+1≤F) 2))
    _=_ := by ring

end Erdos132.CircleFourMeasurements
#print axioms Erdos132.CircleFourMeasurements.canonical_rare
#print axioms Erdos132.CircleFourMeasurements.canonical_uniform
