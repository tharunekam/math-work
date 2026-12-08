import Mathlib.Tactic

namespace Erdos132.F49AffineTangent
open scoped BigOperators

/-- A set of more than half the ambient finite group represents every difference. -/
theorem all_differences {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (large : Fintype.card G < S.card + S.card) (d : G) :
    ∃ a ∈ S, ∃ b ∈ S, a - b = d := by
  classical
  let T := S.image (fun b => d + b)
  have ht : T.card = S.card := by
    exact Finset.card_image_of_injective S (fun _ _ h => add_left_cancel h)
  by_contra no
  have disjoint : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hxT
    apply no
    exact ⟨x, hx, y, hy, by rw [← hxy]; abel⟩
  have small := Finset.card_le_univ (S ∪ T)
  rw [Finset.card_union_of_disjoint disjoint, ht] at small
  omega

abbrev Digit := Fin 49
abbrev Residue := Fin 7

def norm (p : Digit) : Nat := ((p.val % 7)^2 + (p.val / 7)^2) % 7

def tangentValue (u v : Residue) (p : Digit) : Nat :=
  (2 * (p.val / 7) * (u.val * (p.val % 7) + v.val * (p.val / 7))) % 7

def bankSize (u v : Residue) (h : Nat) : Nat :=
  (((Finset.univ : Finset Digit).filter (fun p => norm p = h)).image (tangentValue u v)).card

def profile (u v : Residue) : List Nat :=
  (List.range 6).map (fun j => bankSize u v (j+1))

/-- All nonzero normalized affine deformations have one of three bank profiles. -/
theorem slope_profiles : ∀ (u v : Residue), (u ≠ 0 ∨ v ≠ 0) →
    profile u v = [3,3,2,3,2,2] ∨ profile u v = [2,2,3,2,3,3] ∨
    profile u v = [4,4,4,4,4,4] := by
  decide +kernel

theorem at_least_fifteen (u v : Residue) (nz : u ≠ 0 ∨ v ≠ 0) :
    15 ≤ (profile u v).sum := by
  rcases slope_profiles u v nz with h | h | h <;> rw [h] <;> decide

#print axioms all_differences
#print axioms slope_profiles
#print axioms at_least_fifteen
end Erdos132.F49AffineTangent
