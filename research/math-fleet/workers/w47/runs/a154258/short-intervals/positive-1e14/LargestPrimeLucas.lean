module
public import LucasCheck

public section
namespace A154258.CriticalWindow
open A154258.Block.Lucas
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem q2 : Nat.Prime 2 := by decide

theorem q3 : Nat.Prime 3 := by decide

theorem q5 : Nat.Prime 5 := by decide

theorem q11 : Nat.Prime 11 := by decide

theorem q13 : Nat.Prime 13 := by decide

theorem q19 : Nat.Prime 19 := by decide

theorem q61 : Nat.Prime 61 := by decide

theorem q89 : Nat.Prime 89 := by decide

theorem q179 : Nat.Prime 179 := by decide

theorem q229 : Nat.Prime 229 := by decide

theorem q5857 : Nat.Prime 5857 :=
  prime_of_checks 5857 7 [2,2,2,2,2,3,61] (by decide)
    (PrimeList.cons q2 (PrimeList.cons q2 (PrimeList.cons q2 (PrimeList.cons q2 (PrimeList.cons q2 (PrimeList.cons q3 (PrimeList.cons q61 PrimeList.nil))))))) (by decide) (by decide) (by decide)

theorem q2096807 : Nat.Prime 2096807 :=
  prime_of_checks 2096807 5 [2,179,5857] (by decide)
    (PrimeList.cons q2 (PrimeList.cons q179 (PrimeList.cons q5857 PrimeList.nil))) (by decide) (by decide) (by decide)

theorem q769230422407 : Nat.Prime 769230422407 :=
  prime_of_checks 769230422407 5 [2,3,3,89,229,2096807] (by decide)
    (PrimeList.cons q2 (PrimeList.cons q3 (PrimeList.cons q3 (PrimeList.cons q89 (PrimeList.cons q229 (PrimeList.cons q2096807 PrimeList.nil)))))) (by decide) (by decide) (by decide)

theorem q99999954912911 : Nat.Prime 99999954912911 :=
  prime_of_checks 99999954912911 7 [2,5,13,769230422407] (by decide)
    (PrimeList.cons q2 (PrimeList.cons q5 (PrimeList.cons q13 (PrimeList.cons q769230422407 PrimeList.nil)))) (by decide) (by decide) (by decide)

end A154258.CriticalWindow
#print axioms A154258.CriticalWindow.q99999954912911
