import Mathlib.Tactic
import Mathlib.Data.Fintype.Sigma

namespace Erdos66Work

/-- If A contains disjoint progressions of common step d, count all the
ordered pairs supplied by these progressions at one specified lag k*d.
The embedding assumption expresses disjointness and rules out repetitions
within each progression at the same time. Empty progressions are allowed. -/
theorem progression_pairs {ι : Type*} [Fintype ι] (A : Finset ℕ)
    (start len : ι → ℕ) (d k : ℕ)
    (hinj : Function.Injective
      (fun p : (Σ i, Fin (len i)) => start p.1 + p.2.val * d))
    (hmem : ∀ (i : ι) (j : Fin (len i)), start i + j.val * d ∈ A) :
    (∑ i : ι, (len i - k)) ≤ (A.filter fun x => x + k*d ∈ A).card := by
  classical
  let extend : (Σ i, Fin (len i - k)) → (Σ i, Fin (len i)) :=
    fun p => ⟨p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt (Nat.sub_le _ _)⟩⟩
  have extend_inj : Function.Injective extend := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := congrArg Sigma.fst h
    subst i'
    have hv : j.val = j'.val := congrArg (fun p : (Σ i, Fin (len i)) => p.2.val) h
    have hj : j = j' := Fin.ext hv
    subst j'
    rfl
  let hit (p : (Σ i, Fin (len i - k))) :
      ↥(A.filter fun x => x + k*d ∈ A) := by
    let i := p.1
    let j := p.2.val
    have hj : j < len i - k := p.2.isLt
    have hjk : j + k < len i := by omega
    refine ⟨start i + j*d, Finset.mem_filter.mpr ⟨hmem i (extend p).2, ?_⟩⟩
    simpa [Nat.add_mul, Nat.add_assoc] using hmem i ⟨j+k, hjk⟩
  have hhit : Function.Injective hit := by
    intro p q h
    exact extend_inj (hinj (congrArg Subtype.val h))
  simpa [Fintype.card_sigma] using Fintype.card_le_of_injective hit hhit

end Erdos66Work

#print axioms Erdos66Work.progression_pairs
