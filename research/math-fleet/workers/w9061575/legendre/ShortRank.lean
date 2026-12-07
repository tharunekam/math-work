import FixedRank
import ShortPi
import CommonPrimeTest

namespace A257926Finite.Legendre

open OMA.S_oeis_a257926

theorem rank_from_short_cells (data : ℕ → ℕ) (a x rank : ℕ) (hp : x.Prime)
    (hb : WithinTable a x) (checks : allOK (Machine.checkedFixedChild ShortPi.inclusive data x) a 0 = true)
    (hn : wheel x - Machine.totalFixedLoss ShortPi.inclusive data x a + (a+5) - 1 = rank) :
    prime rank = x := by
  have he : ShortPi.inclusive = fixedCellPi := funext ShortPi.correct
  rw [he] at checks hn
  exact rank_from_fixed_cells data a x rank hp hb checks hn

end A257926Finite.Legendre
