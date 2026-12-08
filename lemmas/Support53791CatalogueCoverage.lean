import Support53791CatalogueInputs

namespace Erdos1052.Support53791.Catalogue

def baseline : List Nat := [3, 5, 7, 13, 127, 163, 1303, 3301, 3361, 8191]

/-- Physical input: every other ordinary prime has a successor made of
a positive power of two, a power of 41, and distinct smaller ordinary
factors from the four available anchors or larger. The factor list is
given in increasing order. No catalogue membership is assumed. -/
def SuccessorLaw (occurs : Nat → Prop) : Prop :=
  ∀ p, occurs p → p ≤ cutoff → p ∈ baseline ∨
    (18128 < p ∧ NoProperDivisor p ∧ ∃ a b : Nat, ∃ parts : List Nat,
      0 < a ∧ parts.Pairwise (· < ·) ∧
      (∀ q ∈ parts, 1303 ≤ q ∧ q < p ∧ occurs q) ∧
      p+1 = 2^a * 41^b * parts.prod)

private theorem baselineSubset : baseline ⊆ primes := by
  have h : baseline.all primes.contains = true := by decide +kernel
  intro p hp
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h p hp)

private theorem large_factor {q : Nat} (h : q ∈ primes) (large : 1303 ≤ q) : q ∈ factors := by
  have eq : primes = [3,5,7,13,127,163] ++ factors := rfl
  rw [eq, List.mem_append] at h
  rcases h with h | h
  · simp at h
    omega
  · exact h

private theorem factorPos : ∀ p ∈ factors, 0 < p := by
  have h : factors.all (fun p => decide (0 < p)) = true := by decide +kernel
  intro p hp
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private def rises : List Nat → Bool
  | a::b::xs => decide (a < b) && rises (b::xs)
  | _ => true

private theorem rises_sorted : ∀ xs : List Nat, rises xs = true → xs.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => by simp
  | a::b::xs, h => by
    simp only [rises, Bool.and_eq_true, decide_eq_true_eq] at h
    have tail := rises_sorted (b::xs) h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_, tail⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp tail).1 c hc)

private theorem factorSorted : factors.Pairwise (· < ·) :=
  rises_sorted _ (by decide +kernel)

/-- The bounded product computation yields catalogue coverage for all
actual ordinary primes by strong induction on the prime. -/
theorem coverage_of_sieve (sieve : ∀ a b, 0<a → a<41 → b<8 → sieveAt a b = true)
    {occurs : Nat → Prop} (law : SuccessorLaw occurs) (p : Nat) :
    occurs p → p ≤ cutoff → p ∈ primes := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro hp hpC
    rcases law p hp hpC with base | ⟨large, prime, a, b, parts, ha, sorted, child, eq⟩
    · exact baselineSubset base
    · have subset : parts ⊆ factors := by
        intro q hq
        obtain ⟨ql, qp, occurs⟩ := child q hq
        exact large_factor (ih q qp occurs (by omega)) ql
      have ordered := sorted_sublist sorted factorSorted subset
      have tpos := product_pos (fun q hq => factorPos q (subset hq))
      have seed_le := Nat.le_mul_of_pos_right (2^a*41^b) tpos
      rw [← eq] at seed_le
      have le2 := Nat.le_mul_of_pos_right (2^a) (Nat.pow_pos (n:=b) (by decide : 0<41))
      have le41 := Nat.le_mul_of_pos_left (41^b) (Nat.pow_pos (n:=a) (by decide : 0<2))
      have aBound : a < 41 := by
        apply Nat.lt_of_not_ge
        intro hc
        have hh := Nat.pow_le_pow_right (n:=2) (by decide) (show 40≤a by omega)
        have greater : cutoff+1 < 2^40 := by decide +kernel
        omega
      have bBound : b < 8 := by
        apply Nat.lt_of_not_ge
        intro hc
        have hh := Nat.pow_le_pow_right (n:=41) (by decide) (show 8≤b by omega)
        have greater : cutoff+1 < 41^8 := by decide +kernel
        omega
      have run := sieve a b ha aBound bBound
      have budget : 2^a*41^b*parts.prod ≤ cutoff+1 := by omega
      have valid : ¬ cutoff+1 < 2^a*41^b := by omega
      simp [sieveAt, valid] at run
      have hit := allForms_sound factorSorted factorPos ordered budget run
      rw [←eq] at hit
      exact hint_mem large prime hit

end Erdos1052.Support53791.Catalogue
