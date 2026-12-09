import SidonBlockMoments
import SquareWindowFive

/-!
Apply the block and shell bounds to a single finite Sidon set at its actual square endpoints.
The finite-realization hypothesis then restricts the possible exponent schedule.
-/

namespace DenseSidon.WindowEnergy
open Finset DenseSidon.Blocks
open scoped BigOperators

def grid (j : ℕ) : ℕ := 2^(j*j)

private theorem grid_mono {i j : ℕ} (h : i≤j) : grid i≤grid j :=
  Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul h h)

private theorem grid_align {i j : ℕ} (h : i≤j) : grid i ∣ grid j :=
  pow_dvd_pow 2 (Nat.mul_le_mul h h)

/-- The area bound applied to actual counts of a finite Sidon set. The entire
range of endpoints fits in [1, grid J squared]. -/
theorem sidon_square_window_sharp (A : Finset ℕ) (J K : ℕ) (S : Finset ℕ)
    (geo : K*K ≤ 2*(J*J)) (indices : ∀ n ∈ S, J≤n+1 ∧ n+2≤K)
    (support : A ⊆ Finset.Icc 1 (grid K)) (hs : IsSidon (A : Set ℕ)) :
    (∑ n ∈ S, ((countPrefix A (grid (n+2))).card : ℚ)^2 / (2:ℚ)^((n+2)*(n+2))) ≤ 153/32 := by
  classical
  let W := grid J
  have hW : 0<W := Nat.pow_pos (by decide : 0<2)
  have room : grid K ≤ W^2 := by
    change (2:ℕ)^(K*K) ≤ (2^(J*J))^2
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have full : A ⊆ Finset.Icc 1 (W^2) := by
    intro x hx
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (support hx)
    exact Finset.mem_Icc.mpr ⟨lo,hi.trans room⟩
  have positive (x : ℕ) (hx : x ∈ A) : 1≤x := (Finset.mem_Icc.mp (support hx)).1
  let B := fun n => shell W (grid (n+1)) (grid (n+2))
  let c := fun i => ((block A W i).card : ℚ)
  let P := fun n => ((countPrefix A (grid (n+1))).card : ℚ)
  have disjoint : Set.PairwiseDisjoint (S : Set ℕ) B := by
    intro i _ j _ ne
    by_cases h : i<j
    · exact shell_disjoint (grid_mono (show i+2≤j+1 by omega))
    · exact (shell_disjoint (grid_mono (show j+2≤i+1 by omega))).symm
  have sub (n : ℕ) (hn : n ∈ S) : B n ⊆ Finset.range W :=
    shell_subset_range hW ((grid_mono (indices n hn).2).trans room)
  have width (n : ℕ) (hn : n ∈ S) : ((B n).card : ℚ)*(W:ℚ) ≤ (2:ℚ)^((n+2)*(n+2)) := by
    have low := (indices n hn).1
    have here : (B n).card * W ≤ (2:ℕ)^((n+2)*(n+2)) :=
      shell_card_mul_le W _ _ (grid_align low) (grid_align (show J≤n+2 by omega))
    exact_mod_cast here
  have area : (∑ i ∈ Finset.range W, (c i)^2) ≤ 4*(W:ℚ) := by
    dsimp only [c]
    exact_mod_cast (block_moments W A full hs).2.2
  have prev (n : ℕ) (_hn : n ∈ S) : (P n)^2 ≤ 3*(2:ℚ)^((n+1)*(n+1)) := by
    have bound : (countPrefix A (grid (n+1))).card^2 ≤ 3*(2:ℕ)^((n+1)*(n+1)) :=
      prefix_square_le_three A positive hs _
    dsimp only [P]
    exact_mod_cast bound
  have late (n : ℕ) (hn : n ∈ S) : 2≤n := by
    have ⟨lo,hi⟩ := indices n hn
    by_cases zero : n=0
    · have jj : J*J≤1*1 := Nat.mul_le_mul (by omega) (by omega)
      have kk : 2*2≤K*K := Nat.mul_le_mul (by omega) (by omega)
      omega
    by_cases one : n=1
    · have jj : J*J≤2*2 := Nat.mul_le_mul (by omega) (by omega)
      have kk : 3*3≤K*K := Nat.mul_le_mul (by omega) (by omega)
      omega
    omega
  have counts (n : ℕ) (hn : n ∈ S) :
      ((countPrefix A (grid (n+2))).card : ℚ) = P n + ∑ i ∈ B n, c i := by
    have low := (indices n hn).1
    have eq := prefix_shell_exact W (grid (n+1)) (grid (n+2)) hW
      (grid_mono (show n+1≤n+2 by omega)) (grid_align low) (grid_align (show J≤n+2 by omega))
      A positive
    dsimp only [P,B,c]
    exact_mod_cast eq
  calc
    _ = ∑ n ∈ S, (P n + ∑ i ∈ B n, c i)^2 / (2:ℚ)^((n+2)*(n+2)) :=
      Finset.sum_congr rfl (fun n hn => by rw [counts n hn])
    _ ≤ _ := square_window_bound_from_two (Finset.range W) S B late disjoint sub c P (by exact_mod_cast hW)
      width area prev

theorem sidon_square_window (A : Finset ℕ) (J K : ℕ) (S : Finset ℕ)
    (geo : K*K ≤ 2*(J*J)) (indices : ∀ n ∈ S, J≤n+1 ∧ n+2≤K)
    (support : A ⊆ Finset.Icc 1 (grid K)) (hs : IsSidon (A : Set ℕ)) :
    (∑ n ∈ S, ((countPrefix A (grid (n+2))).card : ℚ)^2 / (2:ℚ)^((n+2)*(n+2))) ≤ 28/3 :=
  (sidon_square_window_sharp A J K S geo indices support hs).trans (by norm_num)

/-- On the finite-witness hypothesis used in the exact sparse reduction, a
whole interval of degrees with r*d(j) ≥ j² must be shorter than 10*4^r. -/
theorem necessary_schedule_bound (d : ℕ → ℕ)
    (profiles : ∀ m : ℕ, ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 m ∧ IsSidon (A : Set ℕ) ∧
      ∀ j : ℕ, grid j ≤ m → 2 < d j →
        (grid j)^(d j-2) ≤ (Set.Icc 1 (grid j) ∩ (A : Set ℕ)).ncard^(2*d j))
    {J K r : ℕ} (start : 1≤J) (ordered : J≤K) (geo : K*K≤2*(J*J))
    (positive_degree : ∀ j, J<j → j≤K → 2<d j)
    (fast : ∀ j, J<j → j≤K → j*j≤r*d j) : K-J < 10*4^r := by
  classical
  let S := Finset.Ico (J-1) (K-1)
  have ends (n : ℕ) (hn : n ∈ S) : J≤n+1 ∧ n+2≤K := by
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hn
    omega
  obtain ⟨A,support,hs,hit⟩ := profiles (grid K)
  have pos (x : ℕ) (hx : x∈A) : 1≤x := (Finset.mem_Icc.mp (support hx)).1
  let a := fun n => (countPrefix A (grid (n+2))).card
  have deg (n : ℕ) (hn : n ∈ S) : 2<d (n+2) :=
    positive_degree _ (by have := (ends n hn).1; omega) (ends n hn).2
  have slope (n : ℕ) (hn : n ∈ S) : (n+2)*(n+2)≤r*d (n+2) :=
    fast _ (by have := (ends n hn).1; omega) (ends n hn).2
  have sample (n : ℕ) (hn : n ∈ S) : (grid (n+2))^(d (n+2)-2) ≤ (a n)^(2*d (n+2)) := by
    change _ ≤ ((countPrefix A (grid (n+2))).card) ^ _
    rw [prefix_card_eq_ncard A pos]
    exact hit _ (grid_mono (ends n hn).2) (deg n hn)
  have size := fast_schedule_size S a (fun n => d (n+2)) r
    (sidon_square_window A J K S geo ends support hs) deg slope sample
  have cardinal : S.card = K-J := by
    change (Finset.Ico (J-1) (K-1)).card = _
    rw [Nat.card_Ico]
    omega
  rwa [cardinal] at size

end DenseSidon.WindowEnergy
#print axioms DenseSidon.WindowEnergy.sidon_square_window_sharp
#print axioms DenseSidon.WindowEnergy.sidon_square_window
#print axioms DenseSidon.WindowEnergy.necessary_schedule_bound
