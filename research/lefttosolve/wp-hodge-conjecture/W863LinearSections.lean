import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Tactic

/-! Linear sections of an ideal of finite height over an infinite field.
At each step one avoids the finitely many minimal primes of the preceding
sections lying strictly below the distinguished prime. -/
namespace W863LinearSections

variable {K R V : Type*} [Field K] [Infinite K] [CommRing R] [IsNoetherianRing R]
variable [Algebra K R] [AddCommGroup V] [Module K V]

/-- After r linear sections, every prime strictly below m containing their
values has height at least r. No dimension hypothesis on V is necessary. -/
theorem height_after_sections (F : V →ₗ[K] R) (m : Ideal R)
    (span : Ideal.span (Set.range F) = m) (r : ℕ) :
    ∃ v : Fin r → V, ∀ p : Ideal R, p.IsPrime → p < m →
      (∀ i, F (v i) ∈ p) → (r : ℕ∞) ≤ p.height := by
  classical
  induction r with
  | zero => exact ⟨Fin.elim0, fun _ _ _ _ => zero_le _⟩
  | succ r ih =>
    obtain ⟨v, previous⟩ := ih
    let J : Ideal R := Ideal.span (Set.range fun i => F (v i))
    let S : Set (Ideal R) := {p | p ∈ J.minimalPrimes ∧ p < m}
    have finite : S.Finite :=
      (Ideal.finite_minimalPrimes_of_isNoetherianRing R J).subset fun _ hp => hp.1
    letI : Fintype S := finite.fintype
    let bad (p : S) : Submodule K V := (p.val.restrictScalars K).comap F
    have proper (p : S) : bad p ≠ ⊤ := by
      intro eqn
      apply (not_le_of_gt p.property.2)
      rw [← span]
      apply Ideal.span_le.mpr
      rintro _ ⟨w, rfl⟩
      change w ∈ bad p
      rw [eqn]
      exact Submodule.mem_top
    obtain ⟨a, avoids⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad proper
    let w : Fin (r+1) → V := Fin.cons a v
    refine ⟨w, ?_⟩
    intro q hq qm contains
    letI : q.IsPrime := hq
    have old (i : Fin r) : F (v i) ∈ q := by
      simpa only [w, Fin.cons_succ] using contains i.succ
    have fresh : F a ∈ q := by simpa only [w, Fin.cons_zero] using contains 0
    have Jq : J ≤ q := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact old i
    obtain ⟨p, hp, pq⟩ := Ideal.exists_minimalPrimes_le Jq
    letI : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
    have pm : p < m := lt_of_le_of_lt pq qm
    have outside : F a ∉ p := avoids ⟨p, hp, pm⟩
    have strict : p < q := lt_of_le_of_ne pq fun e => outside (e.symm ▸ fresh)
    have before : (r : ℕ∞) ≤ p.height :=
      previous p (Ideal.IsMinimalPrime.isPrime hp) pm
        (fun i => Ideal.IsMinimalPrime.le hp (Ideal.subset_span ⟨i, rfl⟩))
    simpa only [Nat.cast_succ] using
      (add_le_add before (le_rfl : (1 : ℕ∞) ≤ 1)).trans (Ideal.height_add_one_le_of_lt_of_isPrime strict)

/-- If m has height at most r, r linear sections jointly exclude every
strictly smaller prime. The selected sections are elements of the original
coefficient space and can therefore be used as actual coordinate rows. -/
theorem exists_sections (F : V →ₗ[K] R) (m : Ideal R) (hm : m.IsPrime)
    (span : Ideal.span (Set.range F) = m) (r : ℕ) (height : m.height ≤ (r : ℕ∞)) :
    ∃ v : Fin r → V, ∀ p : Ideal R, p.IsPrime → p < m → ∃ i, F (v i) ∉ p := by
  classical
  letI : m.IsPrime := hm
  obtain ⟨v, grows⟩ := height_after_sections F m span r
  refine ⟨v, ?_⟩
  intro p hp pm
  letI : p.IsPrime := hp
  by_contra! all
  have before := grows p hp pm all
  have impossible : (r : ℕ∞) + 1 ≤ (r : ℕ∞) :=
    ((add_le_add before (le_rfl : (1 : ℕ∞) ≤ 1)).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime pm)).trans height
  have rising : (r : ℕ∞) < (r : ℕ∞) + 1 := by exact_mod_cast Nat.lt_succ_self r
  exact (not_le_of_gt rising) impossible

end W863LinearSections
