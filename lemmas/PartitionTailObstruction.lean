module
public import Init

@[expose] public section

namespace PartitionTailProgression

/-- A positive multiple of each 6k-1 in the first n positions. -/
def commonMultiple : Nat → Nat
  | 0 => 1
  | n+1 => (6*(n+1)-1) * commonMultiple n

private theorem common_pos (n : Nat) : 0 < commonMultiple n := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact Nat.mul_pos (by omega) ih

private theorem divides_common (n k : Nat) (hk : 0 < k) (hkn : k ≤ n) :
    6*k-1 ∣ commonMultiple n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : k = n+1
    · subst k
      exact ⟨commonMultiple n, rfl⟩
    · obtain ⟨c,hc⟩ := ih (by omega)
      refine ⟨(6*(n+1)-1)*c, ?_⟩
      change (6*(n+1)-1) * commonMultiple n = _
      rw [hc]
      ac_rfl

/-- For every finite cutoff, the abstract algebraic form p*q*(p-q) can make
every one of the candidates composite, even with q=1 and p>q. -/
theorem counterexamples_for_every_cutoff (n : Nat) :
    ∃ p : Nat, 1 < p ∧ ∀ k : Nat, 0 < k → k ≤ n →
      ∃ d e : Nat, 1 < d ∧ 1 < e ∧ k*p*1*(p-1)-1 = d*e := by
  let L := commonMultiple n
  refine ⟨L+3, by omega, ?_⟩
  intro k hk hkn
  let d := 6*k-1
  obtain ⟨c,hc⟩ : d ∣ L := divides_common n k hk hkn
  have hL : 0 < L := common_pos n
  have hcpos : 0 < c := by
    cases c with
    | zero => simp at hc; omega
    | succ t => exact Nat.zero_lt_succ t
  have hpos : 0 < k*c*(L+5) := Nat.mul_pos (Nat.mul_pos hk hcpos) (by omega)
  refine ⟨d, 1+k*c*(L+5), by dsimp [d]; omega, by omega, ?_⟩
  have hexp : (L+3)*(L+2) = L*(L+5)+6 := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have hsmall : 0 < k*6 := Nat.mul_pos hk (by decide)
  calc
    k*(L+3)*1*(L+3-1)-1 = k*((L+3)*(L+2))-1 := by
      rw [Nat.mul_one, Nat.mul_assoc, show L + 3 - 1 = L + 2 by omega]
    _ = d + k*(L*(L+5)) := by
      rw [hexp, Nat.mul_add]
      dsimp [d]
      rw [Nat.mul_comm 6 k]
      omega
    _ = d + d*(k*c*(L+5)) := by
      rw [hc]
      ac_rfl
    _ = d*(1+k*c*(L+5)) := by rw [Nat.mul_add d 1 (k*c*(L+5)), Nat.mul_one]

#print axioms counterexamples_for_every_cutoff

end PartitionTailProgression
