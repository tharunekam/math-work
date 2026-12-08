import AdjacentEightKernel
import Adj3200001X3200040R000

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.AdjacentEight.Adj3200001X3200040

private theorem join3200001X3200027 {m : ℕ} (lo : 3200001 ≤ m) (hi : m < 3200027) (prime : Nat.Prime m) : Packed m := by
  by_cases h : m < 3200003
  · exact span3200001 lo h prime
  · exact span3200003 (by omega) hi prime

private theorem join3200001X3200033 {m : ℕ} (lo : 3200001 ≤ m) (hi : m < 3200033) (prime : Nat.Prime m) : Packed m := by
  by_cases h : m < 3200027
  · exact join3200001X3200027 lo h prime
  · exact span3200027 (by omega) hi prime

private theorem join3200033X3200041 {m : ℕ} (lo : 3200033 ≤ m) (hi : m < 3200041) (prime : Nat.Prime m) : Packed m := by
  by_cases h : m < 3200039
  · exact span3200033 lo h prime
  · exact span3200039 (by omega) hi prime

private theorem join3200001X3200041 {m : ℕ} (lo : 3200001 ≤ m) (hi : m < 3200041) (prime : Nat.Prime m) : Packed m := by
  by_cases h : m < 3200033
  · exact join3200001X3200033 lo h prime
  · exact join3200033X3200041 (by omega) hi prime

theorem every_prime_root {m : ℕ} (lo : 3200001 ≤ m) (hi : m ≤ 3200040) (prime : Nat.Prime m) : Packed m :=
  join3200001X3200041 lo (by omega) prime

#print axioms every_prime_root

end A154258.AdjacentEight.Adj3200001X3200040
