module
public import ProjectionReducedFinish
public import ProjectionUniversal
public import JoinRootSupport
public section
namespace Erdos132.Coverage.ProjectionDescentIndex

open Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded
open Erdos132.Coverage.ProjectionReducedFinish Erdos132.Coverage.ProjectionFinish
open Erdos132.Coverage.ProjectionUniversal Erdos132.Coverage.ProfileMask
open Erdos132.Coverage.JoinCatalogue Erdos132.Coverage.TriangleJoin

abbrev checkedRoot (i : Id) := ∀ t : Triple, Step i t

theorem exhaustive (rs : List Id) (finished : On checkedRoot rs) (bits : Nat)
    (exactMask : unionMask (fun j : Id => 2^j.val) rs = bits)
    (blocks : (List.range 87).all (rootBlock bits) = true) :
    ∀ i : Id, sites i = 6 → excluded i = false → ∀ t : Triple, Classified (ambient (codes i) t) := by
  apply ProjectionDescent.universal
  intro i six allowed
  have live : qualifies i = true := by simp [qualifies,six,allowed]
  have bit : bits.testBit i.val = true := (root_bits_sound bits blocks i).symm.trans live
  rw [← exactMask] at bit
  obtain ⟨j, mem, test⟩ := hit_of_union (fun r : Id => 2^r.val) rs i.val bit
  have eq : j = i := Fin.ext (of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using test))
  exact eq ▸ finished j mem

/-- A binary index allows small independently checked blocks to be combined
without reducing one list of nearly five thousand roots. -/
abbrev InMask (bits : Nat) := ∀ i : Id, bits.testBit i.val = true → checkedRoot i

theorem singleton (i : Id) (done : checkedRoot i) : InMask (2^i.val) := by
  intro j bit
  have eq : i = j := Fin.ext (of_decide_eq_true (by simpa only [Nat.testBit_two_pow] using bit))
  exact eq ▸ done

theorem union {left right : Nat} (hl : InMask left) (hr : InMask right) : InMask (left ||| right) := by
  intro i hit
  rw [Nat.testBit_or, Bool.or_eq_true] at hit
  exact hit.elim (hl i) (hr i)

theorem of_mask (bits : Nat) (hp : InMask bits)
    (blocks : (List.range 87).all (rootBlock bits) = true) :
    ∀ i : Id, sites i = 6 → excluded i = false → ∀ t : Triple, Classified (ambient (codes i) t) := by
  apply ProjectionDescent.universal
  intro i six good
  apply hp i
  rw [←root_bits_sound bits blocks i]
  simp [qualifies,six,good]

end Erdos132.Coverage.ProjectionDescentIndex
#print axioms Erdos132.Coverage.ProjectionDescentIndex.exhaustive
#print axioms Erdos132.Coverage.ProjectionDescentIndex.of_mask
