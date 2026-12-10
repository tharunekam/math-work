import DensityCover
import DensityProduct
import DensityTotientBound

namespace BinaryCofactorDensity

private theorem count_mul_list_le (ps : List Nat) (M : Nat) (pos : 0 < M)
    (large : ∀ p ∈ ps, 1 < p) (units : ∀ p ∈ ps, M.Coprime p)
    (independent : ps.Pairwise Nat.Coprime) :
    coprimeCount (M*ps.prod) ≤ coprimeCount M * (ps.map (fun p => p-1)).prod := by
  induction ps generalizing M with
  | nil => simp
  | cons p ps ih =>
    have hp := large p List.mem_cons_self
    have hcop := units p List.mem_cons_self
    obtain ⟨others, tail⟩ := List.pairwise_cons.mp independent
    have more := ih (M*p) (Nat.mul_pos pos (by omega))
      (fun t ht => large t (List.mem_cons_of_mem _ ht))
      (fun t ht => (units t (List.mem_cons_of_mem _ ht)).mul_left (others t ht)) tail
    calc
      coprimeCount (M*(p::ps).prod) = coprimeCount ((M*p)*ps.prod) := by
        rw [List.prod_cons, Nat.mul_assoc]
      _ ≤ coprimeCount (M*p) * (ps.map (fun t => t-1)).prod := more
      _ ≤ (coprimeCount M*(p-1)) * (ps.map (fun t => t-1)).prod :=
        Nat.mul_le_mul_right _ (coprimeCount_mul_le M p pos hp hcop)
      _ = coprimeCount M * ((p::ps).map (fun t => t-1)).prod := by
        rw [List.map_cons, List.prod_cons, Nat.mul_assoc]

private theorem prod_odd (ps : List Nat) (odd : ∀ p ∈ ps, p%2 = 1) :
    ps.prod%2 = 1 := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    rw [List.prod_cons, Nat.mul_mod, odd p List.mem_cons_self,
      ih (fun t ht => odd t (List.mem_cons_of_mem _ ht))]

/-- Start at one and adjoin the forbidden prime factors selected for
the two residue classes in the current period. -/
def sieveMod : Nat → Nat
  | 0 => 1
  | j+1 =>
    let M := sieveMod j
    M * (newPrimes M).prod

theorem sieveMod_zero : sieveMod 0 = 1 := rfl

theorem sieveMod_succ (j : Nat) :
    sieveMod (j+1) = sieveMod j * (newPrimes (sieveMod j)).prod := rfl

theorem sieveMod_odd (j : Nat) : sieveMod j % 2 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [sieveMod_succ, Nat.mul_mod, ih, prod_odd _ (fun _ hp => newPrimes_odd hp)]

theorem sieveMod_pos (j : Nat) : 0 < sieveMod j := by
  have h := sieveMod_odd j
  omega

/-- Each actual step adds at least one quarter to the reciprocal of the
surviving proportion, with the denominators cleared. -/
theorem sieveMod_step (j : Nat) :
    (4*sieveMod j+coprimeCount (sieveMod j))*coprimeCount (sieveMod (j+1)) ≤
      4*sieveMod (j+1)*coprimeCount (sieveMod j) := by
  let M := sieveMod j
  let ps := newPrimes M
  have count := count_mul_list_le ps M (sieveMod_pos j)
    (fun _ hp => newPrimes_gt_one hp)
    (fun _ hp => (newPrimes_coprime hp).symm) (newPrimes_pairwise M)
  have step := step_of_floor_cover (fun _ hp => newPrimes_pos hp)
    (newPrimes_floor_sum M (sieveMod_odd j))
  exact Nat.le_trans (Nat.mul_le_mul_left _ count) step

#print axioms sieveMod_zero
#print axioms sieveMod_succ
#print axioms sieveMod_odd
#print axioms sieveMod_pos
#print axioms sieveMod_step

end BinaryCofactorDensity
