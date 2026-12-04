module

public import RealWitness
public import FormalConjectures.ErdosProblems.«963»

@[expose] public section
namespace JSP801
open Finset

/-- Apply the executable exclusion result directly to the exact extremal function
in the original formalization. `A` can contain any selection of the two signs. -/
theorem f_le_of_check (xs : List ℕ) (A : Finset ℤ) (d : ℕ)
    (hm : ∀ x ∈ A, x.natAbs ∈ xs) (hc : excludes xs (d+1) 1 = true) :
    Erdos963.f A.card ≤ d := by
  classical
  have ic : Function.Injective ((↑) : ℤ → ℝ) := Int.cast_injective
  apply Erdos963.f_le (A.image ((↑) : ℤ → ℝ)) (Finset.card_image_of_injective A ic)
  exact real_card_bound_of_check xs A d hm hc

/-- A witness with sufficiently many elements refutes `Erdos963.erdos_963.parts.ii`.
The proof uses only the upstream `f_le` lemma, never its open problem declaration. -/
theorem refute_floor_of_check (xs : List ℕ) (A : Finset ℤ) (d : ℕ)
    (hm : ∀ x ∈ A, x.natAbs ∈ xs) (hc : excludes xs (d+1) 1 = true)
    (hA : 1 ≤ A.card) (hgap : d < Nat.log 2 A.card) :
    ¬ (∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ Erdos963.f n) := by
  intro hall
  exact (Nat.not_lt_of_ge ((hall _ hA).trans (f_le_of_check xs A d hm hc))) hgap

/-- In practical applications the finite premises can be computed by the kernel. -/
theorem refute_floor_signed (xs : List ℕ) (d : ℕ) (hc : excludes xs (d+1) 1 = true)
    (hA : 1 ≤ (signedSet xs).card) (hgap : d < Nat.log 2 (signedSet xs).card) :
    ¬ (∀ n : ℕ, 1 ≤ n → Nat.log 2 n ≤ Erdos963.f n) :=
  refute_floor_of_check xs _ d (fun _ hx ↦ mem_magnitudes hx) hc hA hgap

#print axioms refute_floor_signed
end JSP801
