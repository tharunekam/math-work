import Mathlib

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace MO460505.Q85AllTripleParity

-- Arithmetic support for the dual parity argument; not the catalog root.
def ternaryWeight (n : Nat) : Nat :=
  ((List.range 5).filter fun i => (n / 3^i) % 3 != 0).length

theorem even_word_count :
    ((List.range 243).filter fun n => ternaryWeight n % 2 == 0).length = 121 := by
  decide

theorem weight_two_count :
    ((List.range 243).filter fun n => ternaryWeight n == 2).length = 40 := by
  decide

theorem weight_four_count :
    ((List.range 243).filter fun n => ternaryWeight n == 4).length = 80 := by
  decide

theorem full_rank (r : ℕ) (hr : r ≤ 5) (h : 3^(5-r) ∣ 121) : r = 5 := by
  interval_cases r <;> norm_num at *

theorem active_coordinate_count (n a b c d : ℤ)
    (hn : 0 ≤ n ∧ n ≤ 5)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a+b+c+d=n)
    (h1 : (n-a)%2=0) (h2 : (n-b)%2=0)
    (h3 : (n-c)%2=0) (h4 : (n-d)%2=0) :
    n=4 ∧ a=2 ∧ b=2 ∧ c=0 ∧ d=0 := by
  omega

theorem no_line_partition (k w : ℤ) (hk : k=15) (hw : w=20)
    (h : 2*k ≤ w) : False := by
  omega

end MO460505.Q85AllTripleParity

#print axioms MO460505.Q85AllTripleParity.even_word_count
#print axioms MO460505.Q85AllTripleParity.weight_two_count
#print axioms MO460505.Q85AllTripleParity.weight_four_count
#print axioms MO460505.Q85AllTripleParity.full_rank
#print axioms MO460505.Q85AllTripleParity.active_coordinate_count
#print axioms MO460505.Q85AllTripleParity.no_line_partition
