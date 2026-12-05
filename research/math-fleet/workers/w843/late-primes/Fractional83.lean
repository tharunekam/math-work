import Std

/-! A rational fractional covering of 216 sites, with budget one per prime through 83.
All masses use the same denominator 120. -/

namespace Fleet687.Fractional83

def primes : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83]

def masses : List (Nat × Nat × Nat) := [
  (2,0,120),
  (3,0,120),
  (5,0,120),
  (7,0,46),
  (7,2,43),
  (7,5,29),
  (11,1,8),
  (11,3,29),
  (11,6,80),
  (11,9,2),
  (13,1,76),
  (13,5,43),
  (17,3,32),
  (17,7,76),
  (17,16,10),
  (19,2,30),
  (19,10,46),
  (19,13,42),
  (23,6,28),
  (23,13,80),
  (23,15,11),
  (29,3,2),
  (29,14,81),
  (29,15,17),
  (29,22,3),
  (29,23,15),
  (31,9,29),
  (31,11,27),
  (31,15,32),
  (31,17,4),
  (31,27,13),
  (31,28,12),
  (37,10,39),
  (37,15,29),
  (37,33,51),
  (41,9,20),
  (41,15,16),
  (41,31,50),
  (41,37,32),
  (43,10,33),
  (43,15,31),
  (43,27,37),
  (43,28,18),
  (47,3,55),
  (47,19,6),
  (47,26,15),
  (47,43,42),
  (53,14,10),
  (53,20,63),
  (53,31,27),
  (53,44,19),
  (59,1,14),
  (59,19,53),
  (59,49,51),
  (61,10,43),
  (61,11,39),
  (61,16,27),
  (61,17,9),
  (67,10,16),
  (67,17,29),
  (67,29,48),
  (67,47,25),
  (71,19,33),
  (71,37,14),
  (71,49,24),
  (71,67,47),
  (73,18,27),
  (73,23,56),
  (73,30,5),
  (73,41,19),
  (73,53,11),
  (79,11,56),
  (79,24,10),
  (79,40,24),
  (79,41,27),
  (83,1,25),
  (83,20,77),
  (83,24,17)
]

def selected (p : Nat) : Nat :=
  (masses.map (fun row => if row.1=p then row.2.2 else 0)).sum

def covered (n : Nat) : Nat :=
  (masses.map (fun row => if n%row.1=row.2.1 then row.2.2 else 0)).sum

theorem residues_valid : ∀ row ∈ masses, row.1 ∈ primes ∧ row.2.1 < row.1 := by
  decide +kernel

theorem prime_budget : ∀ p ∈ primes, selected p ≤ 120 := by
  decide +kernel

theorem every_site : ∀ n ∈ List.range 217, 0<n → 120 ≤ covered n := by
  decide +kernel

#print axioms residues_valid
#print axioms prime_budget
#print axioms every_site

end Fleet687.Fractional83
