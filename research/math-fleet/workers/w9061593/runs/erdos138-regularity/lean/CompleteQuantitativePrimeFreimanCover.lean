import OriginalPrimeSharedAffineRows
import CompleteSharedAffineBlocks

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators

/-- The one-dimensional simultaneous cover on an original prime field.
It covers every mark of every sparse input map. All cells use the same
positive ordinary step, every cell stays in the prescribed drift budget,
and every cell has at least half the explicit original power scale. -/
theorem complete_quantitative_prime_freiman_cover {p : ℕ} [Fact p.Prime]
    {I : Type*} [Fintype I] {V : I → Type*} [∀ i, AddCommGroup (V i)]
    (A : I → Finset (ZMod p)) (nonempty : ∀ i, (A i).Nonempty)
    (f : ∀ i, ZMod p → V i) (law : ∀ i, IsAddFreimanHom 6 (A i : Set (ZMod p)) Set.univ (f i))
    (r : I → ℕ) (rank : ∀ i, 1 ≤ r i) (dense : ∀ i, 1 ≤ density (A i)*(4:ℝ)^(r i)) :
    ∃ sets : I → Finset (AddChar (ZMod p) ℂ),
      (∀ i, (sets i).card ≤ ⌈128*(Real.log 2+
        ((4096*(r i)^2*(r i+2)^2 : ℕ) : ℝ)*Real.log (1/density (A i)))⌉₊) ∧
      ∀ (C : ℕ) (R ρ : ℝ), 0 < C → (4*C)^2 ≤ p → 1 ≤ R →
        ((∑ i, (sets i).card : ℕ) : ℝ) ≤ R → 0 < ρ → ρ ≤ 1 →
        (∀ i, ρ ≤ density (A i)/(8*max 1 ((sets i).card : ℝ))) →
        64*R*Real.log (64/ρ) ≤ Real.log (p:ℝ) →
        ∃ (q K : ℕ) (slope : ∀ i, V i) (len : Fin (p/K) → ℕ),
          0 < q ∧ (q : ZMod p) ≠ 0 ∧ 0 < K ∧
          Real.exp (Real.log (p:ℝ)/(64*R)) ≤ 2*(K:ℝ) ∧
          (∀ b, K ≤ len b ∧ C*(q*len b) ≤ p ∧ b.val*K+len b ≤ p) ∧
          Function.Bijective (fun z : (b : Fin (p/K)) × Fin (len b) =>
            (q : ZMod p)*((z.1.val*K+z.2.val : ℕ) : ZMod p)) ∧
          ∀ i b, ∃ c : V i, ∀ j : Fin (len b),
            let x := (q : ZMod p)*((b.val*K+j.val : ℕ) : ZMod p)
            x ∈ A i → f i x=c+j.val • slope i := by
  obtain ⟨sets, ranked, prime⟩ := original_prime_shared_affine_rows A nonempty f law r rank dense
  refine ⟨sets, ranked, ?_⟩
  intro C R ρ cp reserve rp total ρp ρone radius budget
  obtain ⟨q, L, slope, qp, lp, nz, room, lower, all⟩ :=
    prime C R ρ cp reserve rp total ρp ρone radius budget
  have lf : L ≤ p := by
    calc
      L ≤ q*L := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right L qp
      _ ≤ C*(q*L) := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (q*L) cp
      _ ≤ _ := room
  obtain ⟨K, kp, wide, len, sizes, bij, fields⟩ :=
    complete_shared_affine_blocks A f slope (0 : ZMod p) (q : ZMod p) nz lp lf all
  refine ⟨q,K,slope,len,qp,nz,kp,lower.trans (by exact_mod_cast wide),?_,?_,?_⟩
  · intro b
    have span := Nat.mul_le_mul_left C (Nat.mul_le_mul_left q (sizes b).2.1)
    exact ⟨(sizes b).1, span.trans room, (sizes b).2.2⟩
  · simpa only [zero_add] using bij
  · simpa only [zero_add] using fields

end E138Regularity.Higher
