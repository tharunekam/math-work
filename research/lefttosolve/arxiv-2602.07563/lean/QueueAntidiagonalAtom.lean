import QueueAntidiagonalZeroRows
import QueueAntidiagonalBounds

noncomputable section
open scoped BigOperators
namespace WastlundQueueAntidiagonalAtom

open WastlundQueueHoldingProducts WastlundQueueAntidiagonalStages

private theorem multisets_step (nu r : ℕ) :
    (nu : ℝ)*((nu+1).multichoose r : ℝ) = ((r : ℝ)+1)*(nu.multichoose (r+1) : ℝ) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.add_one_mul_choose_eq (nu+r) r)
  rw [Nat.choose_succ_succ'] at h
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  rw [Nat.multichoose_eq,Nat.multichoose_eq,
    show nu+1+r-1=nu+r by omega,show nu+(r+1)-1=nu+r by omega]
  linear_combination h

theorem endpoint_weight {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (i : ℕ) (hi : i ≤ k) (r : ℕ) (hr : r ≤ i) :
    (m.descFactorial i : ℝ) * emptyMass (remaining m n k i r) =
        ((m-i).multichoose r : ℝ) := by
  induction i generalizing r with
  | zero =>
    have he : r=0 := by omega
    subst r
    simp [remaining,stagePaths,emptyMass]
  | succ i ih =>
    let nu := m-(i+1)
    have hdiff : m-i=nu+1 := by dsimp [nu]; omega
    have hbase : base nu 0 = ((m-i : ℕ) : ℝ) := by
      rw [hdiff]
      simp [base]
    have hden : ((m-i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m-i ≠ 0 by omega)
    rw [Nat.descFactorial_succ,Nat.cast_mul]
    cases r with
    | zero =>
      rw [zero_endpoint,hbase,Nat.multichoose_zero_right,Nat.cast_one]
      have hp := ih (by omega) 0 (by omega)
      simp only [Nat.multichoose_zero_right,Nat.cast_one] at hp
      calc
        _ = (m.descFactorial i : ℝ) * emptyMass (remaining m n k i 0) := by
          field_simp [hden] <;> ring
        _ = 1 := hp
    | succ r =>
      rw [positive_endpoint hk hm hn (by omega),hbase]
      have hp := ih (by omega) r (by omega)
      rw [hdiff] at hp
      have hc := multisets_step nu r
      have hj : (r : ℝ)+1 ≠ 0 := (show 0 < (r : ℝ)+1 by positivity).ne'
      calc
        _ = ((nu : ℝ)*((m.descFactorial i : ℝ) * emptyMass (remaining m n k i r))) /
            ((r : ℝ)+1) := by
          dsimp only [nu]
          field_simp [hden,hj] <;> ring
        _ = _ := by
          rw [hp]
          apply (div_eq_iff hj).mpr
          linear_combination hc

private theorem hockey (nu i : ℕ) :
    (∑ r ∈ Finset.range (i+1), nu.multichoose r) = (nu+1).multichoose i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ,ih,Nat.multichoose_succ_succ,Nat.add_comm]

private theorem collect_empty (xs : ℕ → List Atom) (n : ℕ) :
    emptyMass (collect xs n) = ∑ r ∈ Finset.range n, emptyMass (xs r) := by
  induction n with
  | zero => simp [collect,emptyMass]
  | succ n ih => rw [collect,mass_append,ih,Finset.sum_range_succ]

/-- The true total weight of the empty residual path equals 1/i! in every prefix. -/
theorem prefix_total {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n)
    (i : ℕ) (hi : i ≤ k) :
    emptyMass (collect (remaining m n k i) (i+1)) = (i.factorial : ℝ)⁻¹ := by
  have him := hi.trans hm
  have hsum : (m.descFactorial i : ℝ)*emptyMass (collect (remaining m n k i) (i+1)) =
      (m.choose i : ℝ) := by
    rw [collect_empty,Finset.mul_sum]
    calc
      _ = ∑ r ∈ Finset.range (i+1), ((m-i).multichoose r : ℝ) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact endpoint_weight hk hm hn i hi r (by have h := Finset.mem_range.mp hr; omega)
      _ = _ := by
        have h := hockey (m-i) i
        rw [Nat.multichoose_eq (m-i+1) i,show m-i+1+i-1=m by omega] at h
        exact_mod_cast h
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul] at hsum
  have hc : (m.choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos him).ne'
  have hf : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  rw [← one_div]
  apply (eq_div_iff hf).mpr
  apply mul_right_cancel₀ hc
  linear_combination hsum

theorem terminal_total {m n k : ℕ} (hk : 0 < k) (hm : k ≤ m) (hn : k ≤ n) :
    emptyMass (residualTerminal m n k) = (k.factorial : ℝ)⁻¹ :=
  prefix_total hk hm hn k le_rfl

end WastlundQueueAntidiagonalAtom
