module

public import RealWitness
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace JSP801

/-- A successful certificate with enough signed points negates the universal statement
in direct finite-set form, with the original domain, cardinality and dissociation. -/
theorem refute_real_floor_direct (xs : List ℕ) (d : ℕ) (hc : excludes xs (d+1) 1 = true)
    (hA : 1 ≤ (signedSet xs).card) (hgap : d < Nat.log 2 (signedSet xs).card) :
    ¬ (∀ A : Finset ℝ, 1 ≤ A.card → ∃ B ⊆ A,
      Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set ℝ)) := by
  classical
  let A := (signedSet xs).image ((↑) : ℤ → ℝ)
  have hcard : A.card = (signedSet xs).card := Finset.card_image_of_injective _ Int.cast_injective
  intro universal
  obtain ⟨B,hB,hl,hd⟩ := universal A (hcard ▸ hA)
  have hub := real_card_bound_of_check xs (signedSet xs) d (fun _ h ↦ mem_magnitudes h) hc B hB hd
  rw [hcard] at hl
  omega

#print axioms refute_real_floor_direct
end JSP801
