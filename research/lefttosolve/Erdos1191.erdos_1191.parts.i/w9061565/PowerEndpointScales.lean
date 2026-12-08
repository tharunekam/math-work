import EarlyDifferenceDensity

/-!
# Power Endpoint Sidon Scales
-/

namespace PowerEndpointScales

open RankDensityTransfer

private theorem square_growth (k : ℕ) : (k+1)^2 ≤ (4:ℕ)^k := by
  have h : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have h4 : (2^k)^2 = (4:ℕ)^k := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  rw [← h4]
  exact Nat.pow_le_pow_left h 2

theorem scale_bounds (D m k : ℕ) (hm : 1 ≤ m)
    (hk : 12*(D+1)*(m+1) ≤ k) :
    let P := (4:ℕ)^(2*(m*k))
    let T := width D (m*k)*4^k
    2*T ≤ P^2 ∧ T^m ≤ P^(m+1) := by
  let P := (4:ℕ)^(2*(m*k))
  let Q := (4:ℕ)^(2*k)
  let T := width D (m*k)*4^k
  change 2*T ≤ P^2 ∧ T^m ≤ P^(m+1)
  have hmk : k ≤ m*k := by simpa using Nat.mul_le_mul_right k hm
  have hcoef : 2*(D+1)*(3*(m*k)+1) ≤ 4^k := by
    calc
      2*(D+1)*(3*(m*k)+1) ≤ 2*(D+1)*(6*(m+1)*(k+1)) :=
        Nat.mul_le_mul_left _ (by nlinarith [Nat.zero_le (m*k)])
      _ = (12*(D+1)*(m+1))*(k+1) := by ring
      _ ≤ k*(k+1) := Nat.mul_le_mul_right (k+1) hk
      _ ≤ (k+1)^2 := by nlinarith
      _ ≤ 4^k := square_growth k
  have htwo : 2*T ≤ P*Q := by
    change 2*((D+1)*(3*(m*k)+1)*P*4^k) ≤ P*Q
    calc
      _ = (2*(D+1)*(3*(m*k)+1))*(P*4^k) := by ring
      _ ≤ 4^k*(P*4^k) := Nat.mul_le_mul_right _ hcoef
      _ = P*Q := by
        dsimp only [Q]
        rw [show 2*k = k+k by omega, pow_add]
        ring
  have hQP : Q ≤ P := by
    exact Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.mul_le_mul_left 2 hmk)
  have hQm : Q^m = P := by
    dsimp only [Q,P]
    rw [← pow_mul]
    congr 1
    ring
  constructor
  · calc
      2*T ≤ P*Q := htwo
      _ ≤ P*P := Nat.mul_le_mul_left P hQP
      _ = P^2 := (pow_two P).symm
  · calc
      T^m ≤ (P*Q)^m := Nat.pow_le_pow_left (show T ≤ P*Q by omega) m
      _ = P^(m+1) := by rw [mul_pow,hQm,pow_succ]

theorem width_strict (D m : ℕ) (hpos : 0 < m) :
    StrictMono (fun k => width D (m*k)) := by
  have inc : StrictMono (width D) := by
    apply strictMono_nat_of_lt_succ
    intro k
    unfold width
    rw [show 2*(k+1) = 2*k+2 by omega, pow_add]
    have hz : 0 < (D+1)*(4^(2*k)) := by positivity
    norm_num
    nlinarith [Nat.zero_le (D*k*4^(2*k)), Nat.zero_le (k*4^(2*k))]
  intro i j hij
  exact inc (Nat.mul_lt_mul_of_pos_left hij hpos)

theorem width_ratio (D m k : ℕ) :
    width D (m*(k+1)) ≤ ((3*m+1)*4^(2*m))*width D (m*k) := by
  have hcoef : 3*(m*(k+1))+1 ≤ (3*m+1)*(3*(m*k)+1) := by
    nlinarith [Nat.zero_le (m*(m*k))]
  unfold width
  rw [show 2*(m*(k+1)) = 2*(m*k)+2*m by ring, pow_add]
  calc
    _ ≤ (D+1)*((3*m+1)*(3*(m*k)+1))*(4^(2*(m*k))*4^(2*m)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcoef)
    _ = _ := by ring

end PowerEndpointScales
