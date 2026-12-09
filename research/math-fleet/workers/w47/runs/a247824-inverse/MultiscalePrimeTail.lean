import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

namespace A247824Inverse

/-- A prime contributes another factor of two at each dyadic threshold it exceeds. -/
private def weight : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, p => if 2^(k+1) < p then 2 * weight k p else weight k p

private theorem weight_le_power (k p : ℕ) : weight k p ≤ 2^k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    simp only [weight]
    split <;> rw [pow_succ] <;> omega

private theorem weight_le_value (k p : ℕ) (hp : 0<p) : weight k p ≤ p := by
  induction k with
  | zero => simpa [weight] using hp
  | succ k ih =>
    simp only [weight]
    split
    · rename_i h
      have bound := weight_le_power k p
      rw [pow_succ] at h
      omega
    · exact ih

private theorem product_step (bound : ℕ) (w : ℕ → ℕ) (S : Finset ℕ) :
    (∏ p ∈ S, (if bound < p then 2*w p else w p)) =
      (∏ p ∈ S, w p) * 2^(S.filter (fun p => bound<p)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S fresh ih =>
    by_cases h : bound < p <;>
      simp [Finset.prod_insert, Finset.filter_insert, fresh, h, ih,
        pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

private def jumps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, X => jumps k X + (X.primesLE.filter (fun p => 2^(k+1)<p)).card

/-- The accumulated cost of the small-prime exceptions at each threshold. -/
def dyadicLoss : ℕ → ℕ
  | 0 => 0
  | k+1 => dyadicLoss k + Nat.primeCounting (2^(k+1))

private theorem product_eq_jumps (k X : ℕ) :
    (∏ p ∈ X.primesLE, weight k p) = 2^(jumps k X) := by
  induction k with
  | zero => simp [weight,jumps]
  | succ k ih =>
    simp only [weight,jumps,pow_add]
    rw [product_step,ih]

private theorem count_split (b X : ℕ) :
    Nat.primeCounting X ≤ (X.primesLE.filter (fun p => b<p)).card + Nat.primeCounting b := by
  classical
  by_cases cut : b≤X
  · have sets : X.primesLE.filter (fun p => b<p) = X.primesLE \ b.primesLE := by
      ext p
      constructor
      · intro mem
        obtain ⟨hx,large⟩ := Finset.mem_filter.mp mem
        exact Finset.mem_sdiff.mpr ⟨hx,fun hb => (Nat.not_le_of_gt large) (Nat.mem_primesLE.mp hb).1⟩
      · intro mem
        obtain ⟨hx,hb⟩ := Finset.mem_sdiff.mp mem
        apply Finset.mem_filter.mpr
        refine ⟨hx, ?_⟩
        by_contra! small
        exact hb (Nat.mem_primesLE.mpr ⟨small,Nat.prime_of_mem_primesLE hx⟩)
    rw [sets,Finset.card_sdiff_of_subset (Nat.primesLE_mono cut),
      Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
    omega
  · have le := Nat.monotone_primeCounting (Nat.le_of_not_ge cut)
    omega

private theorem count_with_exceptions (k X : ℕ) :
    k*Nat.primeCounting X ≤ jumps k X + dyadicLoss k := by
  induction k with
  | zero => simp [jumps,dyadicLoss]
  | succ k ih =>
    have step := count_split (2^(k+1)) X
    simp only [Nat.succ_mul,jumps,dyadicLoss]
    omega

/-- An elementary bound retaining every dyadic level of each prime. -/
theorem multiscale_prime_count (k X : ℕ) :
    k*Nat.primeCounting X ≤ 2*X + dyadicLoss k := by
  have weighted : (∏ p ∈ X.primesLE, weight k p) ≤ primorial X := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_le_prod' (fun p hp => weight_le_value k p (Nat.prime_of_mem_primesLE hp).pos)
  have powers : (2:ℕ)^(jumps k X) ≤ 2^(2*X) := calc
    _ = ∏ p ∈ X.primesLE, weight k p := (product_eq_jumps k X).symm
    _ ≤ primorial X := weighted
    _ ≤ 4^X := primorial_le_four_pow X
    _ = 2^(2*X) := (pow_mul (2:ℕ) 2 X).symm
  have allowance := (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 powers
  exact (count_with_exceptions k X).trans (Nat.add_le_add_right allowance _)

private theorem initial_loss : dyadicLoss 10 ≤ 396 := by decide +kernel

private theorem loss11 : dyadicLoss 11 ≤ 845 := by
  have step := multiscale_prime_count 10 2048
  have prior := initial_loss
  change 10 * Nat.primeCounting 2048 ≤ 4096 + dyadicLoss 10 at step
  change dyadicLoss 10 + Nat.primeCounting 2048 ≤ 845
  omega

private theorem loss12 : dyadicLoss 12 ≤ 1666 := by
  have step := multiscale_prime_count 11 4096
  have prior := loss11
  change 11 * Nat.primeCounting 4096 ≤ 8192 + dyadicLoss 11 at step
  change dyadicLoss 11 + Nat.primeCounting 4096 ≤ 1666
  omega

private theorem loss13 : dyadicLoss 13 ≤ 3170 := by
  have step := multiscale_prime_count 12 8192
  have prior := loss12
  change 12 * Nat.primeCounting 8192 ≤ 16384 + dyadicLoss 12 at step
  change dyadicLoss 12 + Nat.primeCounting 8192 ≤ 3170
  omega

private theorem loss14 : dyadicLoss 14 ≤ 5934 := by
  have step := multiscale_prime_count 13 16384
  have prior := loss13
  change 13 * Nat.primeCounting 16384 ≤ 32768 + dyadicLoss 13 at step
  change dyadicLoss 13 + Nat.primeCounting 16384 ≤ 5934
  omega

private theorem loss15 : dyadicLoss 15 ≤ 11039 := by
  have step := multiscale_prime_count 14 32768
  have prior := loss14
  change 14 * Nat.primeCounting 32768 ≤ 65536 + dyadicLoss 14 at step
  change dyadicLoss 14 + Nat.primeCounting 32768 ≤ 11039
  omega

private theorem loss16 : dyadicLoss 16 ≤ 20513 := by
  have step := multiscale_prime_count 15 65536
  have prior := loss15
  change 15 * Nat.primeCounting 65536 ≤ 131072 + dyadicLoss 15 at step
  change dyadicLoss 15 + Nat.primeCounting 65536 ≤ 20513
  omega

private theorem loss17 : dyadicLoss 17 ≤ 38179 := by
  have step := multiscale_prime_count 16 131072
  have prior := loss16
  change 16 * Nat.primeCounting 131072 ≤ 262144 + dyadicLoss 16 at step
  change dyadicLoss 16 + Nat.primeCounting 131072 ≤ 38179
  omega

private theorem loss18 : dyadicLoss 18 ≤ 71265 := by
  have step := multiscale_prime_count 17 262144
  have prior := loss17
  change 17 * Nat.primeCounting 262144 ≤ 524288 + dyadicLoss 17 at step
  change dyadicLoss 17 + Nat.primeCounting 262144 ≤ 71265
  omega

private theorem loss19 : dyadicLoss 19 ≤ 133478 := by
  have step := multiscale_prime_count 18 524288
  have prior := loss18
  change 18 * Nat.primeCounting 524288 ≤ 1048576 + dyadicLoss 18 at step
  change dyadicLoss 18 + Nat.primeCounting 524288 ≤ 133478
  omega

private theorem loss20 : dyadicLoss 20 ≤ 250879 := by
  have step := multiscale_prime_count 19 1048576
  have prior := loss19
  change 19 * Nat.primeCounting 1048576 ≤ 2097152 + dyadicLoss 19 at step
  change dyadicLoss 19 + Nat.primeCounting 1048576 ≤ 250879
  omega

private theorem loss21 : dyadicLoss 21 ≤ 473138 := by
  have step := multiscale_prime_count 20 2097152
  have prior := loss20
  change 20 * Nat.primeCounting 2097152 ≤ 4194304 + dyadicLoss 20 at step
  change dyadicLoss 20 + Nat.primeCounting 2097152 ≤ 473138
  omega

private theorem loss22 : dyadicLoss 22 ≤ 895125 := by
  have step := multiscale_prime_count 21 4194304
  have prior := loss21
  change 21 * Nat.primeCounting 4194304 ≤ 8388608 + dyadicLoss 21 at step
  change dyadicLoss 21 + Nat.primeCounting 4194304 ≤ 895125
  omega

private theorem loss23 : dyadicLoss 23 ≤ 1698413 := by
  have step := multiscale_prime_count 22 8388608
  have prior := loss22
  change 22 * Nat.primeCounting 8388608 ≤ 16777216 + dyadicLoss 22 at step
  change dyadicLoss 22 + Nat.primeCounting 8388608 ≤ 1698413
  omega

private theorem loss24 : dyadicLoss 24 ≤ 3231145 := by
  have step := multiscale_prime_count 23 16777216
  have prior := loss23
  change 23 * Nat.primeCounting 16777216 ≤ 33554432 + dyadicLoss 23 at step
  change dyadicLoss 23 + Nat.primeCounting 16777216 ≤ 3231145
  omega

private theorem loss25 : dyadicLoss 25 ≤ 6161978 := by
  have step := multiscale_prime_count 24 33554432
  have prior := loss24
  change 24 * Nat.primeCounting 33554432 ≤ 67108864 + dyadicLoss 24 at step
  change dyadicLoss 24 + Nat.primeCounting 33554432 ≤ 6161978
  omega

private theorem loss26 : dyadicLoss 26 ≤ 11777166 := by
  have step := multiscale_prime_count 25 67108864
  have prior := loss25
  change 25 * Nat.primeCounting 67108864 ≤ 134217728 + dyadicLoss 25 at step
  change dyadicLoss 25 + Nat.primeCounting 67108864 ≤ 11777166
  omega

private theorem loss27 : dyadicLoss 27 ≤ 22554574 := by
  have step := multiscale_prime_count 26 134217728
  have prior := loss26
  change 26 * Nat.primeCounting 134217728 ≤ 268435456 + dyadicLoss 26 at step
  change dyadicLoss 26 + Nat.primeCounting 134217728 ≤ 22554574
  omega

private theorem loss28 : dyadicLoss 28 ≤ 43274036 := by
  have step := multiscale_prime_count 27 268435456
  have prior := loss27
  change 27 * Nat.primeCounting 268435456 ≤ 536870912 + dyadicLoss 27 at step
  change dyadicLoss 27 + Nat.primeCounting 268435456 ≤ 43274036
  omega

private theorem loss29 : dyadicLoss 29 ≤ 83167459 := by
  have step := multiscale_prime_count 28 536870912
  have prior := loss28
  change 28 * Nat.primeCounting 536870912 ≤ 1073741824 + dyadicLoss 28 at step
  change dyadicLoss 28 + Nat.primeCounting 536870912 ≤ 83167459
  omega

private theorem loss30 : dyadicLoss 30 ≤ 160086462 := by
  have step := multiscale_prime_count 29 1073741824
  have prior := loss29
  change 29 * Nat.primeCounting 1073741824 ≤ 2147483648 + dyadicLoss 29 at step
  change dyadicLoss 29 + Nat.primeCounting 1073741824 ≤ 160086462
  omega

private theorem loss31 : dyadicLoss 31 ≤ 308588253 := by
  have step := multiscale_prime_count 30 2147483648
  have prior := loss30
  change 30 * Nat.primeCounting 2147483648 ≤ 4294967296 + dyadicLoss 30 at step
  change dyadicLoss 30 + Nat.primeCounting 2147483648 ≤ 308588253
  omega

private theorem loss32 : dyadicLoss 32 ≤ 595637377 := by
  have step := multiscale_prime_count 31 4294967296
  have prior := loss31
  change 31 * Nat.primeCounting 4294967296 ≤ 8589934592 + dyadicLoss 31 at step
  change dyadicLoss 31 + Nat.primeCounting 4294967296 ≤ 595637377
  omega

private theorem loss33 : dyadicLoss 33 ≤ 1151121957 := by
  have step := multiscale_prime_count 32 8589934592
  have prior := loss32
  change 32 * Nat.primeCounting 8589934592 ≤ 17179869184 + dyadicLoss 32 at step
  change dyadicLoss 32 + Nat.primeCounting 8589934592 ≤ 1151121957
  omega

private theorem loss34 : dyadicLoss 34 ≤ 2227208633 := by
  have step := multiscale_prime_count 33 17179869184
  have prior := loss33
  change 33 * Nat.primeCounting 17179869184 ≤ 34359738368 + dyadicLoss 33 at step
  change dyadicLoss 33 + Nat.primeCounting 17179869184 ≤ 2227208633
  omega

private theorem loss35 : dyadicLoss 35 ≤ 4313875849 := by
  have step := multiscale_prime_count 34 34359738368
  have prior := loss34
  change 34 * Nat.primeCounting 34359738368 ≤ 68719476736 + dyadicLoss 34 at step
  change dyadicLoss 34 + Nat.primeCounting 34359738368 ≤ 4313875849
  omega

private theorem loss36 : dyadicLoss 36 ≤ 8363956686 := by
  have step := multiscale_prime_count 35 68719476736
  have prior := loss35
  change 35 * Nat.primeCounting 68719476736 ≤ 137438953472 + dyadicLoss 35 at step
  change dyadicLoss 35 + Nat.primeCounting 68719476736 ≤ 8363956686
  omega

private theorem loss37 : dyadicLoss 37 ≤ 16231786231 := by
  have step := multiscale_prime_count 36 137438953472
  have prior := loss36
  change 36 * Nat.primeCounting 137438953472 ≤ 274877906944 + dyadicLoss 36 at step
  change dyadicLoss 36 + Nat.primeCounting 137438953472 ≤ 16231786231
  omega

private theorem loss38 : dyadicLoss 38 ≤ 31528748396 := by
  have step := multiscale_prime_count 37 274877906944
  have prior := loss37
  change 37 * Nat.primeCounting 274877906944 ≤ 549755813888 + dyadicLoss 37 at step
  change dyadicLoss 37 + Nat.primeCounting 274877906944 ≤ 31528748396
  omega

private theorem loss39 : dyadicLoss 39 ≤ 61292968821 := by
  have step := multiscale_prime_count 38 549755813888
  have prior := loss38
  change 38 * Nat.primeCounting 549755813888 ≤ 1099511627776 + dyadicLoss 38 at step
  change dyadicLoss 38 + Nat.primeCounting 549755813888 ≤ 61292968821
  omega

private theorem loss40 : dyadicLoss 40 ≤ 119249795086 := by
  have step := multiscale_prime_count 39 1099511627776
  have prior := loss39
  change 39 * Nat.primeCounting 1099511627776 ≤ 2199023255552 + dyadicLoss 39 at step
  change dyadicLoss 39 + Nat.primeCounting 1099511627776 ≤ 119249795086
  omega

private theorem small_slope_of_count (m s bound k loss : ℕ) (positive : 0<m)
    (slope : s≤bound) (estimate : dyadicLoss k ≤ loss)
    (gap : 2*(bound*(m+1322164)-20868473)+loss < k*m) :
    s*(m+1322164) < Nat.nth Nat.Prime (m-1)+20868473 := by
  let x := bound*(m+1322164)-20868473
  have count := multiscale_prime_count k x
  have rank : Nat.primeCounting (Nat.nth Nat.Prime (m-1)) = m := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (m-1)+1)=m
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have scale := Nat.mul_le_mul_right (m+1322164) slope
  by_contra! small
  have inside : Nat.nth Nat.Prime (m-1) ≤ x := by dsimp [x]; omega
  have many : m ≤ Nat.primeCounting x := rank.symm.le.trans (Nat.monotone_primeCounting inside)
  have scaled := Nat.mul_le_mul_left k many
  dsimp only [x] at count
  omega

theorem tail_slopes_through_15 (m s : ℕ) (hm : 296782676≤m) (hs : s≤15) :
    s*(m+1322164) < Nat.nth Nat.Prime (m-1)+20868473 := by
  exact small_slope_of_count m s 15 32 595637377 (by omega) hs loss32 (by omega)

theorem tail_slopes_through_16 (m s : ℕ) (hm : 1113890468≤m) (hs : s≤16) :
    s*(m+1322164) < Nat.nth Nat.Prime (m-1)+20868473 := by
  exact small_slope_of_count m s 16 34 2227208633 (by omega) hs loss34 (by omega)

theorem tail_slopes_through_17 (m s : ℕ) (hm : 4183586659≤m) (hs : s≤17) :
    s*(m+1322164) < Nat.nth Nat.Prime (m-1)+20868473 := by
  exact small_slope_of_count m s 17 36 8363956686 (by omega) hs loss36 (by omega)

theorem tail_slopes_through_18 (m s : ℕ) (hm : 15767304678≤m) (hs : s≤18) :
    s*(m+1322164) < Nat.nth Nat.Prime (m-1)+20868473 := by
  exact small_slope_of_count m s 18 38 31528748396 (by omega) hs loss38 (by omega)

theorem tail_slopes_through_19 (m s : ℕ) (hm : 59629150187≤m) (hs : s≤19) :
    s*(m+1322164) < Nat.nth Nat.Prime (m-1)+20868473 := by
  exact small_slope_of_count m s 19 40 119249795086 (by omega) hs loss40 (by omega)

#print axioms multiscale_prime_count
#print axioms tail_slopes_through_15
#print axioms tail_slopes_through_16
#print axioms tail_slopes_through_17
#print axioms tail_slopes_through_18
#print axioms tail_slopes_through_19
end A247824Inverse
