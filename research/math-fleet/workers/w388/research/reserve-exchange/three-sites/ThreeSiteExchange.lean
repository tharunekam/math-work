import Init.Omega

namespace ThreeSiteExchange

def fixedRows : List (Nat × Nat) := [
  (2, 1), (5, 1), (7, 4), (11, 2), (13, 12), (17, 1), (19, 10),
  (23, 3), (29, 28), (47, 33), (53, 42), (59, 22), (61, 21), (67, 49),
  (71, 58), (73, 4), (79, 14), (83, 46), (89, 27), (97, 1), (101, 54),
  (103, 94), (107, 3), (109, 104), (113, 4), (127, 23), (131, 7), (137, 20),
  (139, 13), (149, 35), (151, 9), (157, 13), (163, 35), (167, 4), (173, 128),
  (179, 6), (181, 11), (191, 17), (193, 92), (197, 24), (199, 14), (211, 8),
  (223, 44), (227, 21), (229, 33), (233, 1), (239, 25), (241, 30), (251, 1),
  (257, 34), (263, 78), (269, 84), (271, 9), (277, 40), (281, 70), (283, 108),
  (293, 15), (307, 274), (311, 122), (313, 2), (317, 114), (331, 3), (337, 218),
  (347, 25), (349, 180), (353, 21), (359, 21), (367, 21), (373, 32), (379, 29),
  (383, 24), (389, 25), (397, 25), (401, 22), (409, 35), (419, 31), (421, 47),
  (431, 39), (433, 50), (439, 59), (443, 57), (449, 53), (457, 53), (461, 53),
  (463, 57), (467, 67), (479, 81), (487, 95), (491, 100), (499, 99), (503, 97),
  (509, 105), (521, 117), (523, 119), (541, 113), (547, 121), (557, 132), (563, 182),
  (569, 190), (571, 224), (577, 232), (587, 240), (593, 278), (599, 282), (601, 304),
  (607, 320), (613, 344)]

def survivesFixed (n : Nat) : Bool :=
  fixedRows.all (fun row => decide (n % row.1 ≠ row.2))

def reserveHit (a b c d n : Nat) : Prop :=
  n % 31 = a ∨ n % 37 = b ∨ n % 41 = c ∨ n % 43 = d

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Exact survivors after removing the donor and all four reserve primes. -/
theorem seven_survivors :
    (List.range 931).filter survivesFixed = [0, 62, 328, 370, 432, 602, 930] := by
  decide +kernel

/-- Restoring just the donor leaves exactly its four reserve anchors. -/
theorem four_anchors :
    (List.range 931).filter (fun n => survivesFixed n && decide (n % 3 ≠ 0)) =
      [62, 328, 370, 602] := by
  decide +kernel

/-- With the four original reserve classes zero, the interval is covered. -/
theorem original_cover :
    (List.range 931).all (fun n => !survivesFixed n || decide (n % 3 = 0) ||
      decide (n % 31 = 0) || decide (n % 37 = 0) ||
      decide (n % 41 = 0) || decide (n % 43 = 0)) = true := by
  decide +kernel

/-- Even unrelated proposed natural residues cannot cover all seven points. -/
theorem seven_uncoverable (a b c d : Nat)
    (h0 : reserveHit a b c d 0)
    (h62 : reserveHit a b c d 62)
    (h328 : reserveHit a b c d 328)
    (h370 : reserveHit a b c d 370)
    (h432 : reserveHit a b c d 432)
    (h602 : reserveHit a b c d 602)
    (h930 : reserveHit a b c d 930) : False := by
  change 0 = a ∨ 0 = b ∨ 0 = c ∨ 0 = d at h0
  change 0 = a ∨ 25 = b ∨ 21 = c ∨ 19 = d at h62
  change 18 = a ∨ 32 = b ∨ 0 = c ∨ 27 = d at h328
  change 29 = a ∨ 0 = b ∨ 1 = c ∨ 26 = d at h370
  change 29 = a ∨ 25 = b ∨ 22 = c ∨ 2 = d at h432
  change 13 = a ∨ 10 = b ∨ 28 = c ∨ 0 = d at h602
  change 0 = a ∨ 5 = b ∨ 28 = c ∨ 27 = d at h930
  omega

/-- No reassignment of all four prime classes liberates the donor on [0,930]. -/
theorem donor_cannot_be_freed (a b c d : Nat) :
    ¬ (∀ n, n < 931 → survivesFixed n = false ∨ reserveHit a b c d n) := by
  intro h
  have isolate (n : Nat) (hn : n < 931) (hs : survivesFixed n = true) :
      reserveHit a b c d n := by
    cases h n hn with
    | inl bad => simp [hs] at bad
    | inr hit => exact hit
  exact seven_uncoverable a b c d
    (isolate 0 (by decide) (by decide +kernel))
    (isolate 62 (by decide) (by decide +kernel))
    (isolate 328 (by decide) (by decide +kernel))
    (isolate 370 (by decide) (by decide +kernel))
    (isolate 432 (by decide) (by decide +kernel))
    (isolate 602 (by decide) (by decide +kernel))
    (isolate 930 (by decide) (by decide +kernel))

#print axioms seven_survivors
#print axioms four_anchors
#print axioms original_cover
#print axioms seven_uncoverable
#print axioms donor_cannot_be_freed

end ThreeSiteExchange
