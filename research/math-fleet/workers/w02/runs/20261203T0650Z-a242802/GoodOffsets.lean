import OMAReductions.R_oeis_a242802_R1

namespace A242802Certificate

open OMA.S_oeis_a242802

def goodOffsets : List ℕ :=
  [2, 3, 4, 6, 7, 10, 11, 13, 17, 18, 21, 31, 37, 40, 41, 46, 48, 49, 52, 53, 58, 60, 64, 66, 70, 71, 72, 73, 75, 81, 85, 92, 93, 96, 100, 102, 109, 117, 119, 140]

/-- Each row gives the offset, its indexed prime, and its prime modular inverse. -/
private def offsetWitnesses : List (ℕ × ℕ × ℕ) :=
  [(2, 3, 2), (3, 5, 2), (4, 7, 2), (6, 13, 11),
   (7, 17, 5), (10, 29, 3), (11, 31, 17), (13, 41, 19),
   (17, 59, 7), (18, 61, 17), (21, 73, 7), (31, 127, 41),
   (37, 157, 17), (40, 173, 13), (41, 179, 131), (46, 199, 13),
   (48, 223, 79), (49, 227, 139), (52, 239, 23), (53, 241, 191),
   (58, 271, 257), (60, 281, 89), (64, 311, 277), (66, 317, 293),
   (70, 349, 5), (71, 353, 179), (72, 359, 5), (73, 367, 181),
   (75, 379, 283), (81, 419, 269), (85, 439, 31), (92, 479, 151),
   (93, 487, 199), (96, 503, 131), (100, 541, 211), (102, 557, 71),
   (109, 599, 11), (117, 643, 11), (119, 653, 439), (140, 809, 757)]

private def checkOffset (row : ℕ × ℕ × ℕ) : Bool :=
  letI : DecidablePred Nat.Prime := Nat.decidablePrime'
  let (k, p, q) := row
  decide (1 ≤ k ∧ p.Prime ∧ Nat.count Nat.Prime p = k - 1 ∧
    q.Prime ∧ q < p ∧ (k * q) % p = 1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1600000 in
private theorem checkedOffsets : offsetWitnesses.all checkOffset = true := by
  decide +kernel

theorem good_of_mem {k : ℕ} (hk : k ∈ goodOffsets) : InA242754 k := by
  change k ∈ offsetWitnesses.map Prod.fst at hk
  rcases List.mem_map.mp hk with ⟨⟨i, p, q⟩, hrow, rfl⟩
  let : DecidablePred Nat.Prime := Nat.decidablePrime'
  have h := List.all_eq_true.mp checkedOffsets (i, p, q) hrow
  change decide (1 ≤ i ∧ p.Prime ∧ Nat.count Nat.Prime p = i - 1 ∧
    q.Prime ∧ q < p ∧ (i * q) % p = 1) = true at h
  obtain ⟨hi, hp, hcount, hq, hlt, hmod⟩ := of_decide_eq_true h
  have hnth : nthPrime i = p := by
    unfold nthPrime
    rw [← hcount]
    exact Nat.nth_count hp
  exact ⟨hi, q, hq, hnth.symm ▸ hlt, hnth.symm ▸ hmod⟩

end A242802Certificate
