import PrimeRank
import MachineCells

namespace A257926Finite.Legendre

open OMA.S_oeis_a257926

def cellPi (n : ℕ) : ℕ := primePrefix (n+1)

theorem cellFacts : Machine.Facts cellPi where
  wheel_ok := wheel_correct
  next_ok := cutoff_next
  rank_ok := cutoff_rank
  prefix_ok n h := (primePrefix_correct (n:=n+1) (by omega)).symm

abbrev WithinTable (a x : ℕ) :=
  a < 1867 ∧ 0 < x ∧ cutoff a ≤ x ∧ x < cutoff (a+1) ^ 2 ∧ x < Machine.xBound

theorem rank_from_cells (data : ℕ → ℕ) (a x rank : ℕ) (hp : x.Prime)
    (hb : WithinTable a x) (checks : allOK (Machine.checkedChild cellPi data x) a 0 = true)
    (hn : wheel x - Machine.totalLoss cellPi data x a + (a+5) - 1 = rank) :
    prime rank = x := by
  obtain ⟨ha, hx, hd, hsq, hlimit⟩ := hb
  have he := Machine.assembled cellFacts data a x hlimit ha.le
    (fun j hj => getOK a 0 j (Nat.zero_le _) (by omega) checks)
  have hv : phi x (cutoff a) = wheel x - Machine.totalLoss cellPi data x a := by omega
  have hf := finish hx hd (cutoff_next a ha) hsq (cutoff_rank a (by omega)) hv
  exact at_inclusive_count hp (hf.trans hn)

end A257926Finite.Legendre
