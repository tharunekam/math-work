import MannDegree
import Mathlib.Data.Nat.Squarefree

open scoped BigOperators IntermediateField
open Finset

namespace Erdos132.Mann

/-- The exponents generate their conductor up to a common rotation. -/
def Generates {I : Type*} (n : ℕ) (e : I → ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ n → ∃ i j, e i % p ≠ e j % p

/-- Each prime in the relative conductor has exponent one and is at most
the number of terms. Rational signs and arbitrary rational weights are allowed. -/
theorem conductor_primes {K I : Type*} [Field K] [CharZero K] [Fintype I]
    {n : ℕ} {z : K} (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (a : I → ℚ) (e : I → ℕ)
    (h : Minimal (fun i => (a i : K) * z ^ e i)) (gen : Generates n e)
    {p : ℕ} (hp : p.Prime) (div : p ∣ n) :
    ¬p ∣ n / p ∧ p ≤ Fintype.card I := by
  classical
  let F := ℚ⟮z ^ p⟯
  let u : F := ⟨z ^ p, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have base : algebraMap F K u = z ^ p := rfl
  have minF : Minimal (fun i => algebraMap F K (a i : F) * z ^ e i) := by
    simpa only [map_ratCast] using h
  have ind := residue_powers hn hp div hz
  obtain ⟨i,j,ne⟩ := gen p hp div
  have sq : ¬p ∣ n / p := by
    intro repeat
    simp only [if_pos repeat] at ind
    apply ne
    exact residues_equal z (hz.ne_zero hn.ne') u base (fun k => (a k : F)) e minF 0
      (fun k => by simpa using Nat.mod_lt (e k) hp.pos) ind i j
  refine ⟨sq, ?_⟩
  by_contra! small
  let rem (k : I) : Fin p := ⟨e k % p, Nat.mod_lt _ hp.pos⟩
  have ns : ¬Function.Surjective rem := by
    intro surj
    have bound := Fintype.card_le_of_surjective rem surj
    simp only [Fintype.card_fin] at bound
    omega
  classical
  simp only [Function.Surjective, not_forall, not_exists] at ns
  obtain ⟨v,miss⟩ := ns
  have absent (k : I) : e k % p ≠ v.val := fun eq => miss k (Fin.ext eq)
  simp only [if_neg sq] at ind
  exact ne (residues_equal z (hz.ne_zero hn.ne') u base (fun k => (a k : F)) e minF
    (p - 1 - v.val) (fun k => avoid_last hp.pos v.isLt (absent k)) ind i j)

/-- Product of all primes at most t, in the finite form used by the checker. -/
def primeProduct (t : ℕ) : ℕ :=
  ∏ p ∈ (range (t+1)).filter Nat.Prime, p

theorem divides_primeProduct {K I : Type*} [Field K] [CharZero K] [Fintype I]
    {n : ℕ} {z : K} (hn : 0 < n) (hz : IsPrimitiveRoot z n) (a : I → ℚ) (e : I → ℕ)
    (h : Minimal (fun i => (a i : K) * z ^ e i)) (gen : Generates n e)
    {t : ℕ} (len : Fintype.card I ≤ t) : n ∣ primeProduct t := by
  have sf : Squarefree n := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro p hp bad
    obtain ⟨k, eq⟩ := bad
    have div : p ∣ n := ⟨p*k, by simpa [Nat.mul_assoc] using eq⟩
    apply (conductor_primes hn hz a e h gen hp div).1
    have eq' : n = p * (p*k) := by simpa [Nat.mul_assoc] using eq
    rw [eq', Nat.mul_div_cancel_left _ hp.pos]
    exact dvd_mul_right _ _)
  have sub : n.primeFactors ⊆ (range (t+1)).filter Nat.Prime := by
    intro p mem
    obtain ⟨hp,div,_⟩ := Nat.mem_primeFactors.mp mem
    have le := ((conductor_primes hn hz a e h gen hp div).2).trans len
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩
  simpa only [Nat.prod_primeFactors_of_squarefree sf, primeProduct] using
    Finset.prod_dvd_prod_of_subset _ _ id sub

end Erdos132.Mann

#print axioms Erdos132.Mann.conductor_primes
#print axioms Erdos132.Mann.divides_primeProduct
