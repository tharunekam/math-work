import Mathlib.Data.Nat.Prime.Defs
import NoPureSuccessor

/-!
# An outside prime in the half-successor of a level-19 root

Every root satisfying the stated congruence has a smaller prime in its
half-successor distinct from 257. The extra residues also exclude 2, 3, and 5.
-/

namespace Repeated257.SmallerRootPrime

-- Write the level-19 input with the same natural-power operation as its Init certificate.
local infixr:80 " ^ₙ " => @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))

private theorem power_or_outside (n : Nat) (hn : 0 < n) :
    (∃ k : Nat, n = 257 ^ k) ∨ (∃ q : Nat, q.Prime ∧ q ∣ n ∧ q ≠ 257) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hone : n = 1
    · exact Or.inl ⟨0, hone⟩
    obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hone
    by_cases hq257 : q = 257
    · subst q
      obtain ⟨d, hd⟩ := hqn
      have hdp : 0 < d := by omega
      have hlt : d < n := by omega
      rcases ih d hlt hdp with ⟨k, hk⟩ | ⟨t, ht, htd, ht257⟩
      · refine Or.inl ⟨k + 1, ?_⟩
        rw [hd, hk, Nat.pow_succ, Nat.mul_comm 257]
      · exact Or.inr ⟨t, ht, Nat.dvd_trans htd (hd ▸ Nat.dvd_mul_left d 257), ht257⟩
    · exact Or.inr ⟨q, hq, hqn, hq257⟩

private theorem twice_half {p : Nat} (hp : p % 1048576 = 1) :
    2 * ((p + 1) / 2) = p + 1 := by
  have hdecomp := Nat.mod_add_div p 1048576
  omega

private theorem outside_of_nonpure {p : Nat} (hp : 1 < p) (hcong : p % 1048576 = 1)
    (hnp : ∀ s : Nat, p + 1 ≠ 2 * 257 ^ s) :
    ∃ q : Nat, q.Prime ∧ q ∣ (p + 1) / 2 ∧ q ≠ 257 ∧ q < p := by
  have hpos : 0 < (p + 1) / 2 := by omega
  rcases power_or_outside ((p + 1) / 2) hpos with ⟨k, hk⟩ | ⟨q, hq, hqdiv, hq257⟩
  · exact False.elim (hnp k ((twice_half hcong).symm.trans (congrArg (2 * ·) hk)))
  · have hle := Nat.le_of_dvd hpos hqdiv
    exact ⟨q, hq, hqdiv, hq257, by omega⟩

/-- Every divisor of the specified cofactor with the root congruence has a
smaller prime distinct from 257 dividing its half-successor. -/
theorem smaller_prime_in_half_successor {p : Nat} (hp : 1 < p) (hcong : p % 1048576 = 1)
    (hd : p ∣ (257 ^ₙ (2 ^ₙ 19 : Nat) + 1) / 2) :
    ∃ q : Nat, q.Prime ∧ q ∣ (p + 1) / 2 ∧ q ≠ 257 ∧ q < p :=
  outside_of_nonpure hp hcong (NoPureSuccessor.cofactor_successor_not_pure hp hcong hd)

private theorem exclude_small {p q : Nat} (hcong : p % 1048576 = 1) (hthree : p % 3 = 1)
    (hfive : ¬5 ∣ p + 1) (hqdiv : q ∣ (p + 1) / 2) :
    q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 := by
  have hbal := twice_half hcong
  have hsum : q ∣ p + 1 := hbal ▸ Nat.dvd_mul_left_of_dvd hqdiv 2
  have hdecomp := Nat.mod_add_div p 1048576
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨d, hd⟩ := hqdiv
    omega
  · rintro rfl
    obtain ⟨d, hd⟩ := hsum
    omega
  · rintro rfl
    exact hfive hsum

/-- With the unitary branch's extra residue conditions the same prime lies
outside 2, 3, 5, and 257, and its strict size bound excludes both semiprime roots. -/
theorem smaller_prime_outside_exceptional_set {p : Nat} (hp : 1 < p) (hcong : p % 1048576 = 1)
    (hd : p ∣ (257 ^ₙ (2 ^ₙ 19 : Nat) + 1) / 2) (hthree : p % 3 = 1) (hfive : ¬5 ∣ p + 1) :
    ∃ q : Nat, q.Prime ∧ q ∣ (p + 1) / 2 ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 257 ∧ q < p := by
  obtain ⟨q, hq, hqdiv, hq257, hlt⟩ := smaller_prime_in_half_successor hp hcong hd
  obtain ⟨htwo, hthree', hfive'⟩ := exclude_small hcong hthree hfive hqdiv
  exact ⟨q, hq, hqdiv, htwo, hthree', hfive', hq257, hlt⟩

end Repeated257.SmallerRootPrime
