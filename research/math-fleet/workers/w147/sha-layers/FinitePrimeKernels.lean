module

public import BSDResearch.FiniteTorsionLayers
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.GroupTheory.OrderOfElement

public section

namespace BSDResearch

variable {A : Type*} [AddCommGroup A]

/-- If each prime kernel is finite, then the kernel of every positive integer is finite. -/
theorem finite_killed_of_prime_kernels
    (hp : ∀ p : ℕ, p.Prime → {x : A | p • x = 0}.Finite) :
    ∀ n : ℕ, n ≠ 0 → {x : A | n • x = 0}.Finite := by
  apply Nat.recOnMul
  · intro h
    exact (h rfl).elim
  · intro _
    apply (Set.finite_singleton (0 : A)).subset
    intro x hx
    exact (one_nsmul x).symm.trans hx
  · intro p hprime _
    exact hp p hprime
  · intro a b ha hb hab
    apply finite_killed_mul a b
    · exact ha (fun h => hab (by simp [h]))
    · exact hb (fun h => hab (by simp [h]))

/-- With prime kernels finite, finiteness of the group is equivalent to one
positive integer annihilating every element. The integer must be uniform. -/
theorem finite_iff_uniform_annihilator
    (hp : ∀ p : ℕ, p.Prime → {x : A | p • x = 0}.Finite) :
    Finite A ↔ ∃ n : ℕ, 0 < n ∧ ∀ x : A, n • x = 0 := by
  constructor
  · intro h
    letI : Finite A := h
    exact ⟨Nat.card A, Nat.card_pos, fun _ => card_nsmul_eq_zero'⟩
  · rintro ⟨n, hn, hx⟩
    letI : Finite {x : A // n • x = 0} :=
      (finite_killed_of_prime_kernels hp n hn.ne').to_subtype
    exact Finite.of_injective (fun x : A => (⟨x, hx x⟩ : {y : A // n • y = 0}))
      (fun _ _ h => congrArg Subtype.val h)

end BSDResearch

#print axioms BSDResearch.finite_killed_of_prime_kernels
#print axioms BSDResearch.finite_iff_uniform_annihilator
