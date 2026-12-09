import MultiplierCover

namespace WilsonJacobi
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Covers every residue modulo 15015 with 92 prescribed integer multipliers. -/
theorem witness_15015 {D : ℕ} (T : Finset ℕ) (large : 2 ≤ D) (val : D=∏ p ∈ T,p)
    (tprime : ∀ p ∈ T,p.Prime) (dis : Disjoint T ({3,5,7,11,13} : Finset ℕ)) (oddT : 2 ∉ T)
    (div : 3071 ∣ D) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ 2974*D-1 ∧ ∃ S : Finset ℕ, S.card=T.card+5+2 ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  let B : Finset ℕ := {3,5,7,11,13}
  let J : List ℕ := [2145,1001,2002,715,1430,2860,1365,2730,2574,1155,2310,455,1820,286,429,1573,2431,770,1925,273,1638,572,1287,1859,2717,910,858,2288,2184,385,1540,2695,1274,2639,260,1625,2379,1755,2093,2275,1105,1183,2548,182,195,767,1092,1547,2132,2834,91,390,546,1118,1456,1898,1924,2483,520,1248,1378,1885,2743,2079,55,924,1749,2100,2134,2904,32,77,99,231,242,252,285,330,344,406,495,616,725,1187,1499,1554,2056,2064,2324,2342,2654,2974]
  have card : B.card=5 := by decide +kernel
  have one : ∀ p ∈ insert 2 B,jacobiSym (p:ℤ) 3071=1 := by
    intro p hp
    simp only [B,mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have result := witness_of_multiplier_cover (Q:=3071) (M:=15015) (C:=2974) T B J
    large val tprime (by decide +kernel) dis oddT (by decide +kernel) (by decide)
    (by decide +kernel) div (by norm_num) one (by decide +kernel) (by decide +kernel)
  simpa only [card] using result

#print axioms witness_15015
end WilsonJacobi
