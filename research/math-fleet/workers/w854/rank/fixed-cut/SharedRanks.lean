import CompactDonor
import W854MeisselBridge

/-!
# One segmented rough-count table for all four forward trajectories

The Meissel decomposition and the exact semiprime contribution come from
the proof used in PR #125387. The odd segmented sieve is due to
@tushargupta-hy. Here all forward queries use the same prime cutoff.
The counterexample is due to Khai-Hoan Nguyen-Dang and the registered
forward reduction is due to @Wrosoly.
-/

open Finset CompactRank10425Wheel H2SegT
namespace W854.FixedCut

private theorem surviving_iff (n y : ℕ) :
    (∀ p ∈ Nat.primesLE y, ¬ p ∣ n) ↔ (∀ m < y+1, 2 ≤ m → ¬ m ∣ n) := by
  constructor
  · intro prime m hm positive divides
    have hp := Nat.minFac_prime (by omega : m ≠ 1)
    have small := Nat.minFac_le (by omega : 0 < m)
    exact prime _ (Nat.mem_primesLE.mpr ⟨by omega, hp⟩) ((Nat.minFac_dvd m).trans divides)
  · intro all p hp
    have small := Nat.le_of_mem_primesLE hp
    exact all p (by omega) (Nat.prime_of_mem_primesLE hp).two_le

private theorem rough_count (x y : ℕ) (cut : 2 ≤ y) :
    ((Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n)).card =
      Fc (y+1) ((x+1)/2) := by
  rw [← phi_Fc (by omega : 3 ≤ y+1)]
  unfold H2Phi.Φ
  have sets : (Icc 1 x).filter (fun n => ∀ p ∈ Nat.primesLE y, ¬ p ∣ n) =
      (Icc 1 x).filter (fun n => ∀ m < y+1, 2 ≤ m → ¬ m ∣ n) := by
    apply filter_congr
    intro n _
    exact surviving_iff n y
  rw [sets]

private def term (x y : ℕ) (table : ℕ → ℕ) (test : ℕ → Bool) (p : ℕ) : ℕ :=
  if y < p then if test p then table (x/p) - table (p-1) else 0 else 0

private theorem pairs_correct {x y z b value : ℕ} (tab : ℕ → ℕ) (prime : ℕ → Bool)
    (ok : ∀ n, n≤b → tab n = Nat.primeCounting n)
    (prime_ok : ∀ n, n≤b → (prime n=true ↔ n.Prime))
    (hz : z≤b) (hq : x/(y+1)≤b)
    (result : semiprimePart tab prime x y 0 (z+1) = value) :
    (∑ p ∈ (Nat.primesLE z).filter (y < ·),
      (Nat.primeCounting (x/p) - Nat.primeCounting (p-1))) = value := by
  have same : (Nat.primesLE z).filter (y<·) =
      (Finset.range (z+1)).filter (fun p => y<p ∧ p.Prime) := by
    ext p
    simp only [Finset.mem_filter,Nat.mem_primesLE,Finset.mem_range,Nat.lt_succ_iff]
    tauto
  rw [same,Finset.sum_filter]
  calc
    _ = ∑ p ∈ Finset.range (z+1), term x y tab prime p := by
      apply Finset.sum_congr rfl
      intro p member
      have pb : p≤b := by have := Finset.mem_range.mp member; omega
      by_cases large : y<p
      · by_cases hp : p.Prime
        · have ub : x/p ≤ x/(y+1) := Nat.div_le_div_left (show y+1≤p by omega) (by omega)
          simp [term,large,hp,(prime_ok p pb).mpr hp,ok _ (le_trans ub hq),ok _ (by omega : p-1≤b)]
        · have no : prime p=false := Bool.eq_false_iff.mpr (mt (prime_ok p pb).mp hp)
          simp [term,large,hp,no]
      · simp [term,large]
    _ = ((List.range (z+1)).map (term x y tab prime)).sum := by
      have rng : Finset.range (z+1) = (List.range (z+1)).toFinset := by ext p; simp
      rw [rng]
      exact List.sum_toFinset (term x y tab prime) (List.nodup_range (n:=z+1))
    _ = value := by
      rw [List.range_eq_range']
      exact result

theorem from_fixed_cut {bound x y z rough pairs rank : ℕ}
    (table : ℕ → ℕ) (test : ℕ → Bool)
    (table_ok : ∀ n, n ≤ bound → table n = Nat.primeCounting n)
    (test_ok : ∀ n, n ≤ bound → (test n = true ↔ n.Prime))
    (cut : 2 ≤ y) (ystart : y ≤ x) (cube : x < (y+1)^3)
    (square : x < (z+1)^2) (lower_sqrt : z*z ≤ x)
    (small_y : y ≤ bound) (small_z : z ≤ bound) (quotient : x/(y+1) ≤ bound)
    (at_stop : Fc (y+1) ((x+1)/2) = rough)
    (semiprimes : semiprimePart table test x y 0 (z+1) = pairs)
    (balance : 1+rank+pairs = rough+table y) : Nat.primeCounting x = rank := by
  apply rank_of_parts (by omega : 1 ≤ x) ystart cube square lower_sqrt
    (a := rough + table y) (b := pairs)
  · rw [legendre_range, rough_count _ _ cut, at_stop,
      Nat.primesLE_card_eq_primeCounting, table_ok _ small_y]
  · exact pairs_correct table test table_ok test_ok small_z quotient semiprimes
  · exact balance

end W854.FixedCut

#print axioms W854.FixedCut.from_fixed_cut
