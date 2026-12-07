import Mathlib

/-! A two-budget weighted-cover certificate, applicable jointly to old
five-rows and residual link four-rows. The concrete pilot is one exact
seven-defect old-row certificate at the eleven-defect extra budget.
The identification of the enumerated tables with PG geometry remains a
separate obligation. -/
namespace FleetHelpers.FiveCoverPGMixedDual

theorem mixed_cover {α β γ : Type*}
    (rows : Finset α) (extras : Finset β) (links : Finset γ)
    (hitE : α → β → Bool) (hitP : α → γ → Bool) (w : α → ℕ) (B L : ℕ)
    (hcover : ∀ q ∈ rows,
      (∃ t ∈ extras, hitE q t = true) ∨ (∃ p ∈ links, hitP q p = true))
    (hE : ∀ t ∈ extras, (∑ q ∈ rows, if hitE q t then w q else 0) ≤ B + L)
    (hP : ∀ p ∈ links, (∑ q ∈ rows, if hitP q p then w q else 0) ≤ B) :
    (∑ q ∈ rows, w q) ≤ (extras.card + links.card) * B + extras.card * L := by
  classical
  calc
    (∑ q ∈ rows, w q) ≤ ∑ q ∈ rows,
        ((∑ t ∈ extras, if hitE q t then w q else 0) +
          (∑ p ∈ links, if hitP q p then w q else 0)) := by
      apply Finset.sum_le_sum
      intro q hq
      rcases hcover q hq with h | h
      · obtain ⟨t, ht, hhit⟩ := h
        have hs : (if hitE q t then w q else 0) ≤
            ∑ t' ∈ extras, if hitE q t' then w q else 0 :=
          Finset.single_le_sum (f := fun t' => if hitE q t' then w q else 0)
            (fun _ _ => Nat.zero_le _) ht
        have hw : w q ≤ ∑ t' ∈ extras, if hitE q t' then w q else 0 := by
          simpa [hhit] using hs
        exact hw.trans (Nat.le_add_right _ _)
      · obtain ⟨p, hp, hhit⟩ := h
        have hs : (if hitP q p then w q else 0) ≤
            ∑ p' ∈ links, if hitP q p' then w q else 0 :=
          Finset.single_le_sum (f := fun p' => if hitP q p' then w q else 0)
            (fun _ _ => Nat.zero_le _) hp
        have hw : w q ≤ ∑ p' ∈ links, if hitP q p' then w q else 0 := by
          simpa [hhit] using hs
        exact hw.trans (Nat.le_add_left _ _)
    _ = (∑ q ∈ rows, ∑ t ∈ extras, if hitE q t then w q else 0) +
        (∑ q ∈ rows, ∑ p ∈ links, if hitP q p then w q else 0) := by
      rw [Finset.sum_add_distrib]
    _ = (∑ t ∈ extras, ∑ q ∈ rows, if hitE q t then w q else 0) +
        (∑ p ∈ links, ∑ q ∈ rows, if hitP q p then w q else 0) := by
      have he : (∑ q ∈ rows, ∑ t ∈ extras, if hitE q t then w q else 0) =
          ∑ t ∈ extras, ∑ q ∈ rows, if hitE q t then w q else 0 := by
        rw [Finset.sum_comm]
      have hp : (∑ q ∈ rows, ∑ p ∈ links, if hitP q p then w q else 0) =
          ∑ p ∈ links, ∑ q ∈ rows, if hitP q p then w q else 0 := by
        rw [Finset.sum_comm]
      rw [he, hp]
    _ ≤ (∑ _t ∈ extras, (B + L)) + (∑ _p ∈ links, B) :=
      Nat.add_le_add (Finset.sum_le_sum hE) (Finset.sum_le_sum hP)
    _ = (extras.card + links.card) * B + extras.card * L := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

theorem mixed_impossible {α β γ : Type*}
    (rows : Finset α) (extras : Finset β) (links : Finset γ)
    (hitE : α → β → Bool) (hitP : α → γ → Bool) (w : α → ℕ)
    (B L total extra : ℕ)
    (hcover : ∀ q ∈ rows,
      (∃ t ∈ extras, hitE q t = true) ∨ (∃ p ∈ links, hitP q p = true))
    (hE : ∀ t ∈ extras, (∑ q ∈ rows, if hitE q t then w q else 0) ≤ B + L)
    (hP : ∀ p ∈ links, (∑ q ∈ rows, if hitP q p then w q else 0) ≤ B)
    (hTotal : extras.card + links.card ≤ total) (hExtra : extras.card ≤ extra)
    (hbad : total * B + extra * L < ∑ q ∈ rows, w q) : False :=
  (not_lt_of_ge ((mixed_cover rows extras links hitE hitP w B L hcover hE hP).trans
    (Nat.add_le_add (Nat.mul_le_mul_right B hTotal) (Nat.mul_le_mul_right L hExtra)))) hbad

def pilotRows : Array Nat :=
  #[213, 230, 316, 341, 405, 453, 465, 468, 555, 716, 790, 1441, 1617,
    2131, 2441, 3348, 4185, 4483, 5170, 5316, 6158]

def pilotWeights : Array Nat :=
  #[1, 3, 3, 1, 1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]

def pgMasks : Array Nat :=
  #[7, 11, 13, 14, 49, 81, 97, 112, 146, 168, 196, 276, 290, 328, 385,
    536, 548, 578, 641, 769, 896, 1042, 1060, 1096, 1154, 1168, 1288,
    1344, 1540, 1568, 2072, 2082, 2116, 2180, 2240, 2306, 2336, 2568,
    2576, 3073, 4116, 4136, 4162, 4232, 4256, 4356, 4368, 4610, 4672,
    5121, 6145, 7168]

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

def pilotHit (q : Fin 21) (t : Fin 234) : Bool :=
  (pilotRows[q.val]! &&& extraMasks[t.val]!) == extraMasks[t.val]!

def pilotWeight (q : Fin 21) : ℕ := pilotWeights[q.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pilot_residual :
    ∀ q : Fin 21, ∀ i : Fin 52,
      (pilotRows[q.val]! &&& pgMasks[i.val]!) = pgMasks[i.val]! →
      (2116650 &&& 2 ^ i.val) ≠ (0 : ℕ) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pilot_valid :
    ∀ t : Fin 234, (∑ q : Fin 21, if pilotHit q t then pilotWeight q else 0) ≤ 3 := by
  decide +kernel

theorem pilot_weight : (∑ q : Fin 21, pilotWeight q) = 51 := by
  decide +kernel

theorem pilot_impossible (extras : Finset (Fin 234))
    (hcover : ∀ q : Fin 21, ∃ t ∈ extras, pilotHit q t = true)
    (hbudget : extras.card ≤ 16) : False := by
  apply mixed_impossible (Finset.univ : Finset (Fin 21)) extras
    (∅ : Finset (Fin 0)) pilotHit (fun _ _ => false) pilotWeight 0 3 28 16
  · intro q _
    exact Or.inl (hcover q)
  · intro t _
    simpa using pilot_valid t
  · simp
  · simpa using hbudget.trans (by decide : (16 : ℕ) ≤ 28)
  · exact hbudget
  · simp [pilot_weight]

end FleetHelpers.FiveCoverPGMixedDual
