import Mathlib

namespace E138Regularity.PhysicalProbeSampling

/-- A local additive extension becomes exactly affine along a consecutive
run whose points and one-step increment lie in its true domain. -/
theorem local_additive_physical_run {V K : Type*} [AddCommGroup V] [Field K]
    (U : Set V) (φ : V → K)
    (add : ∀ x∈U, ∀ y∈U, x+y∈U → φ (x+y)=φ x+φ y)
    (a v : V) (edge : v∈U) {L : ℕ} (inside : ∀ j : ℕ, j<L → a+j•v∈U)
    (j : ℕ) (hj : j<L) : φ (a+j•v)=φ a+(j:K)*φ v := by
  induction j with
  | zero => simp
  | succ j ih =>
    have old : j<L := by omega
    have next : (a+j•v)+v∈U := by
      simpa only [succ_nsmul,add_assoc] using inside (j+1) hj
    have step := add (a+j•v) (inside j old) v edge next
    calc
      φ (a+(j+1)•v) = φ (a+j•v)+φ v := by
        simpa only [succ_nsmul,add_assoc] using step
      _ = φ a+((j+1:ℕ):K)*φ v := by rw [ih old]; push_cast; ring

end E138Regularity.PhysicalProbeSampling
