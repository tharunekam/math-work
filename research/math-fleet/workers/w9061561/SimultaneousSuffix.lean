import RegisteredDifferenceSuffix
import TriangularPairs

namespace W9061561.SimultaneousSuffix

open W9061561.SuffixTriangleLift W9061561.DifferenceSuffix
open W9061561.RegisteredDifferenceSuffix W9061561.TriangularPairs OMA.S_oeis_a087597

/-- An independently large triangular index realizing any decimal residue ending in 1. -/
theorem target_ending_one (q k N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ triangle m % 10 ^ (k + 1) = (10*q+1) % 10 ^ (k+1) := by
  obtain ⟨x, hx⟩ := triangular_suffix_progression q 1 (by unfold GoodDigit; omega) k
  let P : ℕ := 10 ^ (k+1)
  have hp : 0 < P := by dsimp [P]; positivity
  have hpi : 0 < (P : ℤ) := by exact_mod_cast hp
  let r : ℕ := (x % (P : ℤ)).toNat
  have hr : (r : ℤ) = x % (P : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpi.ne')
  let b := r + P*N
  have large : N ≤ b := by
    have hm : 1*N ≤ P*N := Nat.mul_le_mul_right N hp
    dsimp [b]
    omega
  have hz : (b : ℤ) = x + (P : ℤ) * ((N : ℤ) - x / (P : ℤ)) := by
    change ((r + P*N : ℕ) : ℤ) = _
    push_cast
    rw [hr]
    linarith only [Int.emod_add_ediv x (P : ℤ)]
  obtain ⟨e, he⟩ := hx ((N : ℤ) - x / (P : ℤ))
  have hpe : (P : ℤ) = (10 : ℤ) ^ (k+1) := by simp [P]
  rw [← hpe, ← hz] at he
  have ht : triangle (2*b) = 2*b^2+b := by
    unfold triangle
    rw [show 2*b*(2*b+1) = (2*b^2+b)*2 by ring]
    omega
  refine ⟨2*b, by omega, ?_⟩
  rw [ht]
  change (2*b^2+b) ≡ (10*q+1) [MOD P]
  apply Int.natCast_modEq_iff.mp
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-e, ?_⟩
  push_cast
  unfold f at he
  linarith only [he]

/-- For every physically possible word, simultaneously realize its extension by 1
on the registered difference of one actual triangle and the digits of another.
Both of the ordinary triangular indices can be independently arbitrarily large. -/
theorem simultaneous (a : Fin 10) (ds : List (Fin 10)) (N M : ℕ) :
    ∃ n m : ℕ, N ≤ n ∧ M ≤ m ∧
      a040115 (triangle n) % 10 ^ (ds.length + 1) =
        Nat.ofDigits 10 (1 :: edgesFrom a ds) % 10 ^ (ds.length + 1) ∧
      triangle m % 10 ^ (ds.length + 1) =
        Nat.ofDigits 10 (1 :: edgesFrom a ds) % 10 ^ (ds.length + 1) := by
  obtain ⟨b, hn, _, hd⟩ := arbitrary_legal_word_then_one a ds N
  obtain ⟨m, hm, hy⟩ := target_ending_one (Nat.ofDigits 10 (edgesFrom a ds)) ds.length M
  have ht : triangle (2*b) = 2*b^2+b := by
    unfold triangle
    rw [show 2*b*(2*b+1) = (2*b^2+b)*2 by ring]
    omega
  refine ⟨2*b, m, by omega, hm, ?_, ?_⟩
  · simpa only [ht] using hd
  · simpa only [Nat.ofDigits_cons, Nat.add_comm 1] using hy

end W9061561.SimultaneousSuffix
