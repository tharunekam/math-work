prelude
import Init.Omega
import Init.Data.Nat.Div.Basic

namespace FleetHelpers.SignedThirteen4096

def budget : Nat → Nat
  | 0 => 160
  | k + 1 => (k + 14) * budget k / (k + 11)

def falling (n : Nat) : Nat := n * ((n-1) * (n-2))

theorem propagates (u : Nat → Nat) (start : u 13 ≤ 160)
    (advance : ∀ n : Nat, 13 ≤ n → (n-2) * u (n+1) ≤ (n+1) * u n) :
    ∀ k, u (13+k) ≤ budget k := by
  intro k
  induction k with
  | zero => simpa [budget] using start
  | succ k ih =>
    have step := advance (13+k) (by omega)
    have den : 13+k-2 = k+11 := by omega
    have num : 13+k+1 = k+14 := by omega
    rw [den, num] at step
    change u (13 + (k+1)) ≤ (k+14) * budget k / (k+11)
    have idx : 13+(k+1) = k+14 := by omega
    rw [idx]
    apply (Nat.le_div_iff_mul_le (by omega : 0 < k+11)).2
    calc
      u (k+14) * (k+11) = (k+11) * u (k+14) := Nat.mul_comm _ _
      _ ≤ (k+14) * u (13+k) := step
      _ ≤ (k+14) * budget k := Nat.mul_le_mul_left _ ih

set_option maxRecDepth 50000 in
set_option maxHeartbeats 30000000 in
theorem budget4096 : budget 4083 = 6286238456 := by decide

private theorem advance_ratio {a b c d x y p q : Nat} (hc : 0 < c)
    (step : c*b ≤ d*a) (mass : c*y = d*x) (prior : q*a ≤ p*x) :
    q*b ≤ p*y := by
  have scaled : c*(q*b) ≤ c*(p*y) := by
    calc
      c*(q*b) = q*(c*b) := Nat.mul_left_comm _ _ _
      _ ≤ q*(d*a) := Nat.mul_le_mul_left _ step
      _ = d*(q*a) := Nat.mul_left_comm _ _ _
      _ ≤ d*(p*x) := Nat.mul_le_mul_left _ prior
      _ = p*(d*x) := Nat.mul_left_comm _ _ _
      _ = p*(c*y) := by rw [mass]
      _ = c*(p*y) := Nat.mul_left_comm _ _ _
  by_cases done : q*b ≤ p*y
  · exact done
  · have bad : p*y+1 ≤ q*b := by omega
    have bad' := Nat.mul_le_mul_left c bad
    rw [Nat.mul_add, Nat.mul_one] at bad'
    omega

theorem tail (u : Nat → Nat) (start : u 13 ≤ 160)
    (advance : ∀ n : Nat, 13 ≤ n → (n-2) * u (n+1) ≤ (n+1) * u n)
    {n : Nat} (hn : 4096 ≤ n) :
    8583644160 * u n ≤ 785779807 * falling n := by
  have h0 := propagates u start advance 4083
  rw [budget4096] at h0
  change u 4096 ≤ 6286238456 at h0
  have pred : ∀ k, 8583644160 * u (4096+k) ≤ 785779807 * falling (4096+k) := by
    intro k
    induction k with
    | zero =>
      have v := Nat.mul_le_mul_left 8583644160 h0
      have eqn : 8583644160 * 6286238456 = 785779807 * falling 4096 := by decide
      change 8583644160 * u 4096 ≤ 785779807 * falling 4096
      rw [← eqn]
      exact v
    | succ k ih =>
      let m := 4096+k
      have step := advance m (by dsimp [m]; omega)
      have h1 : m+1-1=m := by omega
      have h2 : m+1-2=m-1 := by omega
      have mass : (m-2)*falling (m+1)=(m+1)*falling m := by
        simp only [falling, h1, h2, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      exact advance_ratio (by dsimp [m]; omega : 0 < m-2) step mass ih
  have idx : 4096+(n-4096)=n := by omega
  simpa only [idx] using pred (n-4096)

theorem finite_weighted_gap {mass square cube ordinary repeated forks arcPairs signed : Int}
    (arcs : 2*arcPairs + mass ≤ square)
    (count : 54*signed = 108*ordinary+54*repeated+27*forks-9*cube+
      27*square-81*arcPairs-18*mass)
    (signed_cap : 8583644160*signed ≤ 785779807*(cube-3*square+2*mass)) :
    4291822080*(4*ordinary+2*repeated+forks) + 211428381*square +
      2004958786*mass ≤ 2216387167*cube := by omega

#print axioms budget4096
#print axioms tail
#print axioms finite_weighted_gap
end FleetHelpers.SignedThirteen4096
