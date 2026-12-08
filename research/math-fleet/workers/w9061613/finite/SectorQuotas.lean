import Std

namespace PentominoSectorQuotas

/-- On the 17-square board the four independently enumerated empty-hole
rectangular sector tables have no filling. Therefore the three sectors
other than a largest one never need more than a three-hole catalog. -/
theorem nine (a b c d : Nat) (total : a+b+c+d=9)
    (ha : 1≤a) (hb : 1≤b) (hc : 1≤c) (hd : 1≤d)
    (ab : b≤a) (ac : c≤a) (ad : d≤a) :
    3≤a ∧ a≤6 ∧ b≤3 ∧ c≤3 ∧ d≤3 := by omega

/-- All eleven-hole corner distributions, with a largest sector labeled
first. Reflections handle the unequal anchor widths independently of this
arithmetic partition. -/
theorem eleven (a b c d : Nat) (total : a+b+c+d=11)
    (ha : 2≤a) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ab : b≤a) (ac : c≤a) (ad : d≤a) :
    (a=5 ∧ b=2 ∧ c=2 ∧ d=2) ∨
    (a=4 ∧ ((b=3 ∧ c=2 ∧ d=2) ∨ (b=2 ∧ c=3 ∧ d=2) ∨ (b=2 ∧ c=2 ∧ d=3))) ∨
    (a=3 ∧ ((b=3 ∧ c=3 ∧ d=2) ∨ (b=3 ∧ c=2 ∧ d=3) ∨ (b=2 ∧ c=3 ∧ d=3))) := by omega

end PentominoSectorQuotas

#print axioms PentominoSectorQuotas.nine
#print axioms PentominoSectorQuotas.eleven
