module

public import Witness
public import RelationNormals
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! Finite lower examples for the sharp odd-cardinality thresholds. -/
@[expose] public section
namespace JSP801
open Finset

def odd14Values : List ℕ := [1,3,5,7,9,11,13,15,17,19,21,23,27,29]
def odd14Set : Finset ℤ := {1,3,5,7,9,11,13,15,17,19,21,23,27,29}
def odd14Basis : Fin 5 → ℤ := ![1,3,5,11,21]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem odd14_exclusion : excludes odd14Values 6 1 = true := by decide +kernel

theorem odd14_upper (B : Finset ℤ) (sub : B ⊆ odd14Set) (hd : AddDissociated (B : Set ℤ)) :
    B.card ≤ 5 := by
  have domain : ∀ x ∈ odd14Set, x.natAbs ∈ odd14Values := by decide +kernel
  exact Nat.lt_succ_iff.mp (excludes_correct odd14Values 6 odd14_exclusion B
    (fun x hx ↦ domain x (sub hx)) hd)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem odd14Basis_independent : SignedIndependent odd14Basis := by
  apply (signedIndependent_iff_trits _).mpr
  decide +kernel

theorem odd14_exact :
    odd14Set.card = 14 ∧ (∀ a ∈ odd14Set, 0<a ∧ a%2=1) ∧
    (∃ B ⊆ odd14Set, B.card = 5 ∧ AddDissociated (B : Set ℤ)) ∧
    (∀ B ⊆ odd14Set, AddDissociated (B : Set ℤ) → B.card ≤ 5) := by
  obtain ⟨d,h⟩ := odd14Basis_independent.dissociated_image
  refine ⟨by decide +kernel,by decide +kernel,?_,odd14_upper⟩
  exact ⟨univ.image odd14Basis,by decide +kernel,by simpa only [Fintype.card_fin] using h,d⟩

def odd7Values : List ℕ := [1,3,5,7,9,11,13]
def odd7Set : Finset ℤ := {1,3,5,7,9,11,13}

set_option maxRecDepth 1000000 in
theorem odd7_exclusion : excludes odd7Values 5 1 = true := by decide +kernel

theorem odd7_no_five :
    odd7Set.card = 7 ∧ (∀ a ∈ odd7Set, 0<a ∧ a%2=1) ∧
    ∀ B ⊆ odd7Set, AddDissociated (B : Set ℤ) → B.card ≤ 4 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro B sub hd
  have dom : ∀ x ∈ odd7Set, x.natAbs ∈ odd7Values := by decide +kernel
  exact Nat.lt_succ_iff.mp (excludes_correct odd7Values 5 odd7_exclusion B
    (fun x hx ↦ dom x (sub hx)) hd)

#print axioms odd14_exact
#print axioms odd7_no_five
end JSP801
