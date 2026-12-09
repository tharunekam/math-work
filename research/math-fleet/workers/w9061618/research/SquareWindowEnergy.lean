import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Cauchy–Schwarz bounds the contribution of each shell, and a telescoping ratio estimate
controls the old mass across square checkpoints.
-/

namespace DenseSidon.WindowEnergy
open Finset
open scoped BigOperators

/-- The mass gained in one shell costs its share of the block square sum.
No uniform distribution of points within the shell is assumed. -/
theorem shell_cauchy {ι : Type*} (I : Finset ι) (c : ι → ℚ) {N W : ℚ}
    (hn : 0<N) (hw : 0<W) (width : (I.card : ℚ)*W≤N) :
    (∑ i ∈ I, c i)^2 / N ≤ (∑ i ∈ I, (c i)^2)/W := by
  apply (div_le_div_iff₀ hn hw).2
  have en : 0≤∑ i ∈ I, (c i)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    (∑ i ∈ I, c i)^2 * W ≤ ((I.card : ℚ) * ∑ i ∈ I, (c i)^2) * W :=
      mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq (s:=I) (f:=c)) hw.le
    _ = (∑ i ∈ I, (c i)^2) * ((I.card : ℚ)*W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left width en

/-- A reusable bound for any disjoint shells of complete W-wide blocks. Here
P is the count before each shell and M its lower endpoint. -/
theorem window_energy {ι κ : Type*} [DecidableEq ι]
    (U : Finset ι) (S : Finset κ) (shell : κ → Finset ι)
    (disjoint : Set.PairwiseDisjoint (S : Set κ) shell)
    (sub : ∀ j ∈ S, shell j ⊆ U) (c : ι → ℚ) (N M P : κ → ℚ) {W : ℚ}
    (hw : 0<W) (hn : ∀ j ∈ S, 0<N j)
    (width : ∀ j ∈ S, ((shell j).card : ℚ)*W≤N j)
    (energy : (∑ i ∈ U, (c i)^2) ≤ 4*W)
    (old : ∀ j ∈ S, (P j)^2 ≤ 4*M j) :
    (∑ j ∈ S, (P j + ∑ i ∈ shell j, c i)^2 / N j) ≤
      8 + 8*(∑ j ∈ S, M j/N j) := by
  classical
  let E := fun j => ∑ i ∈ shell j, (c i)^2
  have cover : S.biUnion shell ⊆ U := by
    intro i hi
    obtain ⟨j,hj,hi⟩ := Finset.mem_biUnion.mp hi
    exact sub j hj hi
  have used : (∑ j ∈ S, E j) ≤ 4*W := by
    change (∑ j ∈ S, ∑ i ∈ shell j, (c i)^2) ≤ _
    rw [← Finset.sum_biUnion disjoint]
    exact (Finset.sum_le_sum_of_subset_of_nonneg cover (fun i _ _ => sq_nonneg (c i))).trans energy
  have scaled : (∑ j ∈ S, E j / W) ≤ 4 := by
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hw).2 used
  have one (j : κ) (hj : j ∈ S) :
      (P j + ∑ i ∈ shell j, c i)^2 / N j ≤ 2*(E j / W) + 8*(M j/N j) := by
    let H := ∑ i ∈ shell j, c i
    have upper : (P j+H)^2 ≤ 2*H^2 + 2*(P j)^2 := by nlinarith [sq_nonneg (P j-H)]
    have localBound : H^2/N j ≤ E j/W := shell_cauchy _ _ (hn j hj) hw (width j hj)
    have prev := div_le_div_of_nonneg_right (old j hj) (hn j hj).le
    rw [mul_div_assoc] at prev
    have divided := div_le_div_of_nonneg_right upper (hn j hj).le
    rw [add_div,mul_div_assoc,mul_div_assoc] at divided
    change (P j+H)^2 / N j ≤ _
    linarith
  calc
    _ ≤ ∑ j ∈ S, (2*(E j/W)+8*(M j/N j)) := Finset.sum_le_sum one
    _ = 2*(∑ j ∈ S, E j/W)+8*(∑ j ∈ S, M j/N j) := by
      simp only [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by linarith

/-- The successive endpoint ratios at square checkpoints form a summable
geometric tail even if the finite horizon is arbitrarily large. -/
theorem square_ratio (n : ℕ) :
    (2 : ℚ)^((n+1)*(n+1)) / 2^((n+2)*(n+2)) = 1/(8*4^n) := by
  have exp : (n+2)*(n+2) = (n+1)*(n+1) + (2*n+3) := by ring
  have fac : (2 : ℚ)^((n+2)*(n+2)) = 2^((n+1)*(n+1)) * (4^n*8) := by
    rw [exp,pow_add,pow_add,pow_mul (2:ℚ) 2 n] <;> norm_num
  rw [fac]
  field_simp
  <;> ring

theorem square_ratio_partial (k : ℕ) :
    (∑ n ∈ Finset.range k, (1:ℚ)/(8*4^n)) + 1/(6*4^k) = 1/6 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ,pow_succ]
    calc
      _ = (∑ n ∈ Finset.range k, (1:ℚ)/(8*4^n)) + 1/(6*4^k) := by
        field_simp
        <;> ring
      _ = 1/6 := ih

theorem square_ratio_sum_le (S : Finset ℕ) :
    (∑ n ∈ S, (2:ℚ)^((n+1)*(n+1)) / 2^((n+2)*(n+2))) ≤ 1/6 := by
  classical
  simp only [square_ratio]
  let k := S.sup id + 1
  have cov : S ⊆ Finset.range k := by
    intro n hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hn))
  have cap := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (1:ℚ)/(8*4^n)) cov
    (fun _ _ _ => by positivity)
  have lower : 0 ≤ (1:ℚ)/(6*4^k) := by positivity
  linarith [square_ratio_partial k]

/-- One integer inequality on the proposed schedule forces a numerical mass
at each checkpoint. No real powers are involved. -/
theorem scheduled_mass {j k r a : ℕ} (hk : 2<k) (slope : j*j ≤ r*k)
    (hit : ((2:ℕ)^(j*j))^(k-2) ≤ a^(2*k)) :
    (2:ℕ)^(j*j) ≤ 4^r*a^2 := by
  let N := (2:ℕ)^(j*j)
  have nt : N^2 ≤ ((4:ℕ)^r)^k := by
    calc
      N^2 = (2:ℕ)^((j*j)*2) := (Nat.pow_mul _ _ _).symm
      _ ≤ (2:ℕ)^(2*(r*k)) := Nat.pow_le_pow_right (by decide : 0<2)
        (by rw [Nat.mul_comm (j*j) 2]; exact Nat.mul_le_mul_left 2 slope)
      _ = ((4:ℕ)^r)^k := by rw [Nat.pow_mul 2 2 (r*k)]; exact Nat.pow_mul 4 r k
  have mixed := Nat.mul_le_mul hit nt
  have main : N^k ≤ (4^r*a^2)^k := by
    calc
      N^k = N^(k-2)*N^2 := by rw [←Nat.pow_add,show k-2+2=k by omega]
      _ ≤ a^(2*k)*(4^r)^k := mixed
      _ = (4^r)^k*(a^2)^k := by rw [←Nat.pow_mul a 2 k]; exact Nat.mul_comm _ _
      _ = (4^r*a^2)^k := (Nat.mul_pow _ _ _).symm
  exact Nat.le_of_not_gt fun bad => (Nat.not_lt_of_ge main) (Nat.pow_lt_pow_left bad (by omega))

/-- For square checkpoints, the old mass leaking into later shells costs at
most 4/3 in the squared density sum. Indices n denote the grid point n+2. -/
theorem square_window_bound {ι : Type*} [DecidableEq ι] (U : Finset ι) (S : Finset ℕ)
    (shell : ℕ → Finset ι) (disjoint : Set.PairwiseDisjoint (S : Set ℕ) shell)
    (sub : ∀ j ∈ S, shell j ⊆ U) (c : ι → ℚ) (P : ℕ → ℚ) {W : ℚ}
    (hw : 0<W)
    (width : ∀ j ∈ S, ((shell j).card : ℚ)*W ≤ (2:ℚ)^((j+2)*(j+2)))
    (energy : (∑ i ∈ U, (c i)^2) ≤ 4*W)
    (old : ∀ j ∈ S, (P j)^2 ≤ 4*(2:ℚ)^((j+1)*(j+1))) :
    (∑ j ∈ S, (P j + ∑ i ∈ shell j, c i)^2 / (2:ℚ)^((j+2)*(j+2))) ≤ 28/3 := by
  have window := window_energy U S shell disjoint sub c
    (fun j => (2:ℚ)^((j+2)*(j+2))) (fun j => (2:ℚ)^((j+1)*(j+1))) P
    hw (fun _ _ => by positivity) width energy old
  linarith [square_ratio_sum_le S]

/-- Too many checkpoints with r*d(j) ≥ j² contradict the square-window
bound, including when the underlying finite witness changes with the horizon. -/
theorem fast_schedule_size (S : Finset ℕ) (count degree : ℕ → ℕ) (r : ℕ)
    (area : (∑ j ∈ S, (count j : ℚ)^2 / (2:ℚ)^((j+2)*(j+2))) ≤ 28/3)
    (degree_ok : ∀ j ∈ S, 2 < degree j)
    (slope : ∀ j ∈ S, (j+2)*(j+2) ≤ r*degree j)
    (hit : ∀ j ∈ S, ((2:ℕ)^((j+2)*(j+2)))^(degree j-2) ≤ (count j)^(2*degree j)) :
    S.card < 10*4^r := by
  have mass (j : ℕ) (hj : j ∈ S) :
      (1:ℚ)/4^r ≤ (count j : ℚ)^2/(2:ℚ)^((j+2)*(j+2)) := by
    have integer := scheduled_mass (degree_ok j hj) (slope j hj) (hit j hj)
    have h : (2:ℚ)^((j+2)*(j+2)) ≤ (4:ℚ)^r*(count j : ℚ)^2 := by exact_mod_cast integer
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simpa only [one_mul,mul_comm] using h
  have cap : (S.card : ℚ)/(4:ℚ)^r ≤ 28/3 := calc
    _ = ∑ _j ∈ S, (1:ℚ)/4^r := by simp [div_eq_mul_inv,nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum mass).trans area
  have hsmall : (S.card : ℚ) < 10*(4:ℚ)^r :=
    (div_lt_iff₀ (by positivity)).mp (lt_of_le_of_lt cap (by norm_num))
  exact_mod_cast hsmall

end DenseSidon.WindowEnergy
#print axioms DenseSidon.WindowEnergy.shell_cauchy
#print axioms DenseSidon.WindowEnergy.window_energy
#print axioms DenseSidon.WindowEnergy.square_ratio
#print axioms DenseSidon.WindowEnergy.square_ratio_partial
#print axioms DenseSidon.WindowEnergy.square_ratio_sum_le
#print axioms DenseSidon.WindowEnergy.scheduled_mass
#print axioms DenseSidon.WindowEnergy.square_window_bound
#print axioms DenseSidon.WindowEnergy.fast_schedule_size
