import Mathlib

/-! Exact nonnegative integer cover duals and a pilot for ten missing PG triples.
The pilot checks the actual 32 nonzero-weight rows of native seed 19812464
against the 234 enumerated noncollinear old triples. Identification of these
tables with all relevant geometric objects is not part of this module. -/
namespace FleetHelpers.FiveCoverPGWeightedDual

theorem weighted_cover {α β : Type*} (rows : Finset α) (extras : Finset β)
    (hit : α → β → Bool) (w : α → ℕ) (B : ℕ)
    (hcover : ∀ q ∈ rows, ∃ t ∈ extras, hit q t = true)
    (hbound : ∀ t ∈ extras, (∑ q ∈ rows, if hit q t then w q else 0) ≤ B) :
    (∑ q ∈ rows, w q) ≤ extras.card * B := by
  classical
  calc
    (∑ q ∈ rows, w q) ≤ ∑ q ∈ rows, ∑ t ∈ extras, if hit q t then w q else 0 := by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨t, ht, hhit⟩ := hcover q hq
      have hs : (if hit q t then w q else 0) ≤
          ∑ t' ∈ extras, if hit q t' then w q else 0 :=
        Finset.single_le_sum (f := fun t' => if hit q t' then w q else 0)
          (fun _ _ => Nat.zero_le _) ht
      simpa [hhit] using hs
    _ = ∑ t ∈ extras, ∑ q ∈ rows, if hit q t then w q else 0 := by
      rw [Finset.sum_comm]
    _ ≤ ∑ _t ∈ extras, B := Finset.sum_le_sum hbound
    _ = extras.card * B := by simp

theorem dual_impossible {α β : Type*} (rows : Finset α) (extras : Finset β)
    (hit : α → β → Bool) (w : α → ℕ) (B budget : ℕ)
    (hcover : ∀ q ∈ rows, ∃ t ∈ extras, hit q t = true)
    (hbound : ∀ t ∈ extras, (∑ q ∈ rows, if hit q t then w q else 0) ≤ B)
    (hbudget : extras.card ≤ budget) (hbad : budget * B < ∑ q ∈ rows, w q) :
    False :=
  (not_lt_of_ge ((weighted_cover rows extras hit w B hcover hbound).trans
    (Nat.mul_le_mul_right B hbudget))) hbad

def rowMasks : Array Nat :=
  #[314, 358, 422, 465, 598, 689, 714, 810, 1081, 1109, 1250, 1315, 1413,
    1603, 1673, 1810, 2101, 2131, 2153, 2441, 2691, 2821, 3094, 3210,
    4147, 4185, 4197, 4483, 4741, 4873, 5146, 5254]

def extraMasks : Array Nat :=
  #[19, 21, 22, 25, 26, 28, 35, 37, 38, 41, 42, 44, 50, 52, 56, 67, 69, 70, 73,
    74, 76, 82, 84, 88, 98, 100, 104, 131, 133, 134, 137, 138, 140, 145, 148,
    152, 161, 162, 164, 176, 193, 194, 200, 208, 224, 259, 261, 262, 265, 266,
    268, 273, 274, 280, 289, 292, 296, 304, 321, 322, 324, 336, 352, 386, 388,
    392, 400, 416, 448, 515, 517, 518, 521, 522, 524, 529, 530, 532, 545, 546,
    552, 560, 577, 580, 584, 592, 608, 642, 644, 648, 656, 672, 704, 770, 772,
    776, 784, 800, 832, 1027, 1029, 1030, 1033, 1034, 1036, 1041, 1044, 1048,
    1057, 1058, 1064, 1072, 1089, 1090, 1092, 1104, 1120, 1153, 1156, 1160,
    1184, 1216, 1281, 1282, 1284, 1296, 1312, 1408, 1537, 1538, 1544, 1552,
    1600, 1664, 1792, 2051, 2053, 2054, 2057, 2058, 2060, 2065, 2066, 2068,
    2081, 2084, 2088, 2096, 2113, 2114, 2120, 2128, 2144, 2177, 2178, 2184,
    2192, 2208, 2305, 2308, 2312, 2320, 2368, 2432, 2561, 2562, 2564, 2592,
    2624, 2688, 2816, 3074, 3076, 3080, 3088, 3104, 3136, 3200, 3328, 3584,
    4099, 4101, 4102, 4105, 4106, 4108, 4113, 4114, 4120, 4129, 4130, 4132,
    4144, 4161, 4164, 4168, 4176, 4192, 4225, 4226, 4228, 4240, 4288, 4353,
    4354, 4360, 4384, 4416, 4480, 4609, 4612, 4616, 4624, 4640, 4736, 4864,
    5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 5632, 6146, 6148, 6152,
    6160, 6176, 6208, 6272, 6400, 6656]

def pilotHit (q : Fin 32) (t : Fin 234) : Bool :=
  (rowMasks[q.val]! &&& extraMasks[t.val]!) == extraMasks[t.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pilot_valid :
    ∀ t : Fin 234, (∑ q : Fin 32, if pilotHit q t then (1 : ℕ) else 0) ≤ 2 := by
  decide +kernel

theorem pilot_impossible (extras : Finset (Fin 234))
    (hcover : ∀ q : Fin 32, ∃ t ∈ extras, pilotHit q t = true)
    (hbudget : extras.card ≤ 15) : False := by
  apply dual_impossible (Finset.univ : Finset (Fin 32)) extras pilotHit
    (fun _ => 1) 2 15
  · intro q _
    exact hcover q
  · intro t _
    exact pilot_valid t
  · exact hbudget
  · decide

end FleetHelpers.FiveCoverPGWeightedDual
