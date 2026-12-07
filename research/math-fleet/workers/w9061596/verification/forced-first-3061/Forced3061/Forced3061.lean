import PrefixForcing
import Prefix2063

namespace Prefix1471Consequences

/-- In the 1471/1531 window, the first support prime beyond 1531 is 3061 for p > 2^67. -/
theorem forced_3061 {p : ℕ} (hp : p.Prime) (high : 400 < p) (res : p%3 = 2)
    (far : 2^67 < p) {T : Finset ℕ} (allowed : PrefixForcing.Allowed T)
    (bal : PrefixForcing.Balance p T) (fixed : T.filter (·≤1531) = PrefixForcing.Base) :
    PrefixForcing.Exact T 3061 := by
  have above : 2^49 < p := lt_of_le_of_lt (by decide : (2:ℕ)^49 ≤ 2^67) far
  rcases PrefixForcing.two_exact hp high res above allowed bal fixed with h2063 | h3061
  · have sort : insert 2063 PrefixForcing.Base =
        ({5,11,19,23,31,37,43,73,127,383,1471,1531,2063} : Finset ℕ) := by decide
    exact (Prefix2063.exclude_2063 hp high res far allowed bal (h2063.trans sort)).elim
  · exact h3061

end Prefix1471Consequences
