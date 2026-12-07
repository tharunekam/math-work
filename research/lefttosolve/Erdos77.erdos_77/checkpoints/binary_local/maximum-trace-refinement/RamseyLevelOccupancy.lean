import RamseyCubeLevelGraph

namespace Erdos77CubeLevel

open SimpleGraph

/-- Number of positions m,...,m+d-1 where the previous diagonal Ramsey
number already clears the cubic exponential level. -/
noncomputable def highCount (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => highCount m d + if 3^(m+d)≤diagonalRamsey (m+d)-1 then 1 else 0

theorem highCount_le (m d : ℕ) : highCount m d≤d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [highCount]
    split <;> omega

theorem highCount_eq (m d : ℕ) : highCount m d =
    ((Finset.range d).filter (fun j => 3^(m+j)≤diagonalRamsey (m+j)-1)).card := by
  induction d with
  | zero => simp [highCount]
  | succ d ih =>
    rw [highCount,Finset.range_succ,Finset.filter_insert]
    split <;> simp [*,Finset.mem_filter]

/-- Every high position in a whole index interval replaces one factor
68 with the graph-specific factor 81/14, counted without division. -/
theorem growth_by_occupancy (m d : ℕ) (start : 256≤m) :
    14^(highCount m d)*diagonalRamsey (m+d) ≤
      81^(highCount m d)*68^(d-highCount m d)*diagonalRamsey m := by
  induction d with
  | zero => simp [highCount]
  | succ d ih =>
    let n := m+d
    let j := highCount m d
    have within : j≤d := highCount_le m d
    have next : m+(d+1)=n+1 := by dsimp [n]; omega
    by_cases high : 3^n≤diagonalRamsey n-1
    · have cnt : highCount m (d+1)=j+1 := by
        change highCount m d + (if 3^n≤diagonalRamsey n-1 then 1 else 0) = j+1
        rw [if_pos high]
      rw [cnt,next,show d+1-(j+1)=d-j by omega,Nat.pow_succ 14,Nat.pow_succ 81]
      have edge := successor_at_three (k := n) (by dsimp [n]; omega) high
      calc
        _ = 14^j*(14*diagonalRamsey (n+1)) := by ac_rfl
        _ ≤ 14^j*(81*diagonalRamsey n) := Nat.mul_le_mul_left _ edge
        _ = 81*(14^j*diagonalRamsey n) := by ac_rfl
        _ ≤ 81*(81^j*68^(d-j)*diagonalRamsey m) := Nat.mul_le_mul_left _ ih
        _ = _ := by ac_rfl
    · have cnt : highCount m (d+1)=j := by
        change highCount m d + (if 3^n≤diagonalRamsey n-1 then 1 else 0) = j
        rw [if_neg high,Nat.add_zero]
      rw [cnt,next,show d+1-j=d-j+1 by omega,Nat.pow_succ 68]
      have edge := Erdos77Traces.diagonal_successor (k := n) (by dsimp [n]; omega)
      calc
        _ ≤ 14^j*(68*diagonalRamsey n) := Nat.mul_le_mul_left _ edge
        _ = 68*(14^j*diagonalRamsey n) := by ac_rfl
        _ ≤ 68*(81^j*68^(d-j)*diagonalRamsey m) := Nat.mul_le_mul_left _ ih
        _ = _ := by ac_rfl

end Erdos77CubeLevel

#print axioms Erdos77CubeLevel.highCount_le
#print axioms Erdos77CubeLevel.highCount_eq
#print axioms Erdos77CubeLevel.growth_by_occupancy
