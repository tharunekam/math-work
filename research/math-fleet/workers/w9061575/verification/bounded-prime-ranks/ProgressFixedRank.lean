import PrimeIndex
import WheelData
import RankCutoffs
import FixedCells

namespace A257926Finite.Legendre.CheckedProgress

open OMA.S_oeis_a257926

def fixedCellPi (n : ℕ) : ℕ := primePrefix (n+1)

theorem fixedCellFacts : Machine.Facts fixedCellPi where
  wheel_ok := wheel_correct
  next_ok := cutoff_next
  rank_ok := cutoff_rank
  prefix_ok n h := (primePrefix_correct (n:=n+1) (by omega)).symm

abbrev WithinTable (a x : ℕ) :=
  a < 1867 ∧ 0 < x ∧ cutoff a ≤ x ∧ x < cutoff (a+1) ^ 2 ∧ x < Machine.xBound

theorem rank_from_fixed_cells (data : ℕ → ℕ) (a x rank : ℕ) (hp : x.Prime)
    (hb : WithinTable a x) (checks : allOK (Machine.checkedFixedChild fixedCellPi data x) a 0 = true)
    (hn : wheel x - Machine.totalFixedLoss fixedCellPi data x a + (a+5) - 1 = rank) :
    prime rank = x := by
  obtain ⟨ha, hx, hd, hsq, hlimit⟩ := hb
  have he := Machine.fixed_assembled fixedCellFacts data a x hlimit ha.le
    (fun j hj => getOK a 0 j (Nat.zero_le _) (by omega) checks)
  have hv : phi x (cutoff a) = wheel x - Machine.totalFixedLoss fixedCellPi data x a := by omega
  have hnxt := cutoff_next a ha
  have hcut : ∀ q : ℕ, q.Prime → cutoff a < q → x < q^2 := by
    intro q hq hdq
    exact lt_of_lt_of_le hsq (Nat.pow_le_pow_left (hnxt.minimal q hq hdq) 2)
  have htotal := phi_cut hx hd hcut
  rw [cutoff_rank a (by omega), hv] at htotal
  have hcount : x.primeCounting = rank := by omega
  change Nat.count Nat.Prime (x+1) = rank at hcount
  rw [Nat.count_succ, if_pos hp] at hcount
  exact prime_at_of_count hp (by omega)

end A257926Finite.Legendre.CheckedProgress
