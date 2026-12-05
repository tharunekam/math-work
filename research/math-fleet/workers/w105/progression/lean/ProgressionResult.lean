import ProgressionRows

namespace A308734Progression

theorem every_member_represented {n : Nat} (hlo : 2^49 ≤ n) (hhi : n < 2^50)
    (hres : n % 81522374472 = 20979465583) : Represents n := by
  change 562949953421312 ≤ n at hlo
  change n < 1125899906842624 at hhi
  have hdiv := Nat.mod_add_div n 81522374472
  have inside : n / 81522374472 - 6906 < 6905 := by omega
  have index : n = 563014497569215 + 81522374472 * (n / 81522374472 - 6906) := by omega
  exact index ▸ progression_covered _ inside

end A308734Progression
