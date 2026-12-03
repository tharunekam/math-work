import BankCore
import SmallCaps

namespace A379773.FiniteBank

def cachedValueFrom (i : ℕ) : List ℕ → ℕ
  | [] => 1
  | e :: es => shortPrimes[i]! ^ e * cachedValueFrom (i+1) es

theorem valueFrom_cached (i : ℕ) (es : List ℕ) (hi : i + es.length ≤ 34) :
    valueFrom i es = cachedValueFrom i es := by
  induction es generalizing i with
  | nil => rfl
  | cons e es ih =>
    simp only [List.length_cons] at hi
    rw [valueFrom, cachedValueFrom, short_prime_table i (by omega),
      ih (i+1) (by omega)]

end A379773.FiniteBank
