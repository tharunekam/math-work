prelude
import PrimeHeight

namespace DenseSidon.MixedRadix

/-- All sufficiently large primes exceed every modulus used by their own word. -/
theorem active_modulus_lt_label {p j q : Nat} (hp : 2^50 ≤ p) (hj : j < primeHeight p)
    (hq : q ≤ 2^(2*j+2)) : q < p := by
  have pos : p ≠ 0 := by omega
  have lg : 50 ≤ p.log2 := (Nat.le_log2 pos).2 hp
  let t := (p.log2-1)/2
  have ht : 24 ≤ t := by dsimp [t]; omega
  have sq := Nat.mul_le_mul_right t ht
  have raised : 21*(p.log2+1) ≤ 8*(t*t) := by dsimp [t] at *; omega
  have hh := primeHeight_le pos Nat.lt_log2_self raised
  have hsmall : 2*j+2 < p.log2 := by dsimp [t] at hh; omega
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hq (Nat.pow_lt_pow_right (by decide) hsmall))
    (Nat.log2_self_le pos)

/-- If all but the fixed initial prime labels have been counted, the dyadic
    Chebyshev lower bound supplies the required number of words at stage k. -/
theorem supply_after_cutoff {k count M : Nat} (hk : 1100 ≤ k)
    (L : Nat) (hL : L = (8*(k*k))/21)
    (estimate : 2^(L-1) ≤ (L-1)*count + L)
    (covered : count ≤ M + 2^50) : 2^(L-4*k) ≤ M := by
  let t := L-4*k
  have sq := Nat.mul_le_mul_right k hk
  have ht : 50 ≤ t := by change 50 ≤ L-4*k; omega
  have cutoff : 2^50 ≤ 2^t := Nat.pow_le_pow_right (by decide) ht
  have pos : 0 < 2^t := Nat.pow_pos (by decide)
  have kbound : k ≤ 2^k := Nat.le_of_lt Nat.lt_two_pow_self
  have square := Nat.mul_le_mul kbound kbound
  rw [←Nat.pow_add] at square
  have e : k+k=2*k := by omega
  rw [e] at square
  have Lbound : L ≤ 2^(2*k) := by omega
  by_cases bad : M < 2^t
  · have many : count ≤ 2*2^t := by omega
    have grow := Nat.mul_le_mul (show L-1 ≤ L by omega) many
    have re : L*(2*2^t)+L = L*(2*2^t+1) := by rw [Nat.mul_succ]
    have upper := Nat.mul_le_mul Lbound (show 2*2^t+1 ≤ 4*2^t by omega)
    have ident : 2^(2*k)*(4*2^t) = 2^(2*k+2+t) := by
      rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
    have actual : 2^(L-1) ≤ 2^(2*k+2+t) := by
      rw [←ident]
      exact Nat.le_trans estimate (Nat.le_trans (Nat.add_le_add_right grow L) (re ▸ upper))
    have ex : 2*k+2+t < L-1 := by dsimp [t] at *; omega
    have opposite := Nat.pow_lt_pow_right (by decide : 1<2) ex
    omega
  · exact Nat.le_of_not_gt bad

def stageCutoff (k : Nat) : Nat := 2^(k*k+3*k)

theorem stageCutoff_strict (k : Nat) : stageCutoff k < stageCutoff (k+1) := by
  apply Nat.pow_lt_pow_right (by decide)
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

/-- Every integer after the first certified cutoff lies in one of the intervals. -/
theorem stage_window {N s : Nat} (hn : stageCutoff s ≤ N) :
    ∃ k, s ≤ k ∧ stageCutoff k ≤ N ∧ N < stageCutoff (k+1) := by
  have loop (m : Nat) : ∃ k, s ≤ k ∧ stageCutoff k ≤ stageCutoff s + m ∧
      stageCutoff s + m < stageCutoff (k+1) := by
    induction m with
    | zero => exact ⟨s,Nat.le_refl _,Nat.le_refl _,stageCutoff_strict s⟩
    | succ m ih =>
      obtain ⟨k,hk,hlo,hhi⟩ := ih
      by_cases h : stageCutoff s + (m+1) < stageCutoff (k+1)
      · exact ⟨k,hk,by omega,h⟩
      · have q := stageCutoff_strict (k+1)
        exact ⟨k+1,by omega,by omega,by omega⟩
  have id : stageCutoff s + (N-stageCutoff s) = N := by omega
  simpa [id] using loop (N-stageCutoff s)

end DenseSidon.MixedRadix
#print axioms DenseSidon.MixedRadix.active_modulus_lt_label
#print axioms DenseSidon.MixedRadix.supply_after_cutoff
#print axioms DenseSidon.MixedRadix.stage_window
