import Init.Omega

namespace W388CyclicFour

def fixedRows : List (Nat × Nat) := [
  (2, 1), (3, 2), (7, 5), (11, 1), (13, 3), (17, 12), (19, 3),
  (23, 1), (31, 2), (43, 4), (47, 1), (59, 1), (61, 28), (67, 10),
  (71, 17), (73, 18), (79, 6), (83, 30), (89, 4), (97, 5), (101, 21),
  (103, 14), (107, 14), (109, 9), (113, 14), (127, 3), (131, 55), (137, 66),
  (139, 45), (149, 72), (151, 51), (157, 52), (163, 160), (167, 1), (173, 36),
  (179, 11), (181, 11), (191, 6), (193, 10), (197, 6), (199, 5), (211, 112),
  (223, 3), (227, 7), (229, 9), (233, 2), (239, 5), (241, 5), (251, 1),
  (257, 1), (263, 5), (269, 5), (271, 11), (277, 9), (281, 13), (283, 21),
  (293, 23), (307, 51), (311, 67), (313, 76), (317, 84), (331, 108), (337, 113),
  (347, 125), (349, 132), (353, 154), (359, 149), (367, 156), (373, 214), (379, 256)]

def survives (n : Nat) : Bool :=
  fixedRows.all (fun row => decide (n % row.1 ≠ row.2))

def hit (a b c d n : Nat) : Prop :=
  n % 37 = a ∨ n % 29 = b ∨ n % 53 = c ∨ n % 41 = d

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem fixed_survivors : (List.range 551).filter survives = [0, 58, 106, 270, 280, 444, 492, 550] := by
  decide +kernel

theorem four_anchors : (List.range 551).filter (fun n => survives n && decide (n % 5 ≠ 0)) =
    [58, 106, 444, 492] := by
  decide +kernel

theorem original_cover : (List.range 551).all (fun n => !survives n || decide (n % 5 = 0) ||
    decide (n % 37 = 58 % 37) || decide (n % 29 = 106 % 29) ||
    decide (n % 53 = 492 % 53) || decide (n % 41 = 444 % 41)) = true := by
  decide +kernel

/-- For each exposed site in cyclic order and each reserve prime, the complete list
    of compatible anchors is a singleton. The four rows are the four distinct shifts. -/
theorem cyclic_options :
    ([280, 550, 270, 0] : List Nat).map (fun n =>
      ([37, 29, 53, 41] : List Nat).map (fun p =>
        ([58, 106, 492, 444] : List Nat).filter (fun u => decide (n % p = u % p)))) =
    [[[58], [106], [492], [444]],
     [[106], [492], [444], [58]],
     [[492], [444], [58], [106]],
     [[444], [58], [106], [492]]] := by
  decide +kernel

theorem eight_uncoverable {a b c d : Nat}
    (h0 : hit a b c d 0)
    (h58 : hit a b c d 58)
    (h106 : hit a b c d 106)
    (h270 : hit a b c d 270)
    (h280 : hit a b c d 280)
    (h444 : hit a b c d 444)
    (h492 : hit a b c d 492)
    (h550 : hit a b c d 550) : False := by
  change 0 = a ∨ 0 = b ∨ 0 = c ∨ 0 = d at h0
  change 21 = a ∨ 0 = b ∨ 5 = c ∨ 17 = d at h58
  change 32 = a ∨ 19 = b ∨ 0 = c ∨ 24 = d at h106
  change 11 = a ∨ 9 = b ∨ 5 = c ∨ 24 = d at h270
  change 21 = a ∨ 19 = b ∨ 15 = c ∨ 34 = d at h280
  change 0 = a ∨ 9 = b ∨ 20 = c ∨ 34 = d at h444
  change 11 = a ∨ 28 = b ∨ 15 = c ∨ 0 = d at h492
  change 32 = a ∨ 28 = b ∨ 20 = c ∨ 17 = d at h550
  omega

theorem donor_cannot_be_freed (a b c d : Nat) :
    ¬ (∀ n, n < 551 → survives n = false ∨ hit a b c d n) := by
  intro cover
  have at_site (n : Nat) (bound : n < 551) (good : survives n = true) : hit a b c d n := by
    cases cover n bound with
    | inl bad => simp [good] at bad
    | inr h => exact h
  exact eight_uncoverable
    (at_site 0 (by decide) (by decide +kernel))
    (at_site 58 (by decide) (by decide +kernel))
    (at_site 106 (by decide) (by decide +kernel))
    (at_site 270 (by decide) (by decide +kernel))
    (at_site 280 (by decide) (by decide +kernel))
    (at_site 444 (by decide) (by decide +kernel))
    (at_site 492 (by decide) (by decide +kernel))
    (at_site 550 (by decide) (by decide +kernel))

#print axioms fixed_survivors
#print axioms four_anchors
#print axioms original_cover
#print axioms cyclic_options
#print axioms eight_uncoverable
#print axioms donor_cannot_be_freed

end W388CyclicFour
