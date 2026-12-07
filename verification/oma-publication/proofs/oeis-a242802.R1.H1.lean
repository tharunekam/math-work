import OMAReductions.R_oeis_a242802_R1

-- Exact finite target: all n from 4 through 3000.
-- Certificate data are checked in Lean; the infinite H2 tail remains separate.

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


namespace A242802Certificate

/-- Trial division through 55 suffices for all positive primes used below. -/
private def trialPrime (p : Nat) : Bool :=
  decide (2 ≤ p ∧ p < 56 * 56) &&
    (List.range 54).all (fun i => decide (p < (i + 2) * (i + 2) ∨ p % (i + 2) ≠ 0))

private theorem trialPrime_sound {p : Nat} (h : trialPrime p = true) : p.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨lower, upper⟩, trials⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨lower, ?_⟩
  intro d hd hs divides
  have bound : p.sqrt < 56 := Nat.sqrt_lt.mpr upper
  have test := trials (d - 2) (List.mem_range.mpr (by omega))
  rw [show d - 2 + 2 = d by omega] at test
  rcases test with above | rem
  · exact (Nat.not_lt_of_ge (Nat.le_sqrt.mp hs)) above
  · exact rem (Nat.mod_eq_zero_of_dvd divides)

private def checkBlock : Nat → List Nat → Bool
  | _, [] => true
  | first, k :: ks =>
    decide (k ∈ goodOffsets) && decide (k ≤ first) &&
      trialPrime (first - k) && checkBlock (first + 1) ks

private theorem extractBlock (ks : List Nat) (first n : Nat)
    (valid : checkBlock first ks = true)
    (lower : first ≤ n) (upper : n < first + ks.length) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k := by
  induction ks generalizing first with
  | nil => simp at upper; omega
  | cons k ks ih =>
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at valid
    rcases valid with ⟨⟨⟨member, le⟩, prime⟩, tail⟩
    by_cases eq : first = n
    · exact ⟨first - k, k, trialPrime_sound prime, member, by omega⟩
    · apply ih (first + 1) tail (by omega)
      simp only [List.length_cons] at upper
      omega

private def offsets4 : List Nat := [2, 2, 3, 2, 3, 2, 3, 4, 7, 2, 3, 2, 3, 4, 7, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 2, 3, 4, 7, 6]

private theorem block4 (n : Nat) (hl : 4 ≤ n) (hu : n < 68) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets4 4 n (by decide) hl hu

private def offsets68 : List Nat := [7, 2, 3, 4, 11, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 2, 3, 4, 17, 6, 7, 2, 3, 4, 11, 6, 7, 18, 31, 2, 3, 4, 13, 2, 3, 2, 3, 4, 7, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 18, 13, 10, 11, 18, 13, 18, 21, 2, 3, 4]

private theorem block68 (n : Nat) (hl : 68 ≤ n) (hu : n < 132) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets68 68 n (by decide) hl hu

private def offsets132 : List Nat := [31, 2, 3, 4, 53, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 2, 3, 4, 21, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 2]

private theorem block132 (n : Nat) (hl : 132 ≤ n) (hu : n < 196) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets132 132 n (by decide) hl hu

private def offsets196 : List Nat := [3, 4, 7, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 18, 13, 2, 3, 4, 17, 6, 7, 40, 21, 10, 11, 60, 13, 2, 3, 4, 17, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 4, 17, 6, 7, 2]

private theorem block196 (n : Nat) (hl : 196 ≤ n) (hu : n < 260) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets196 196 n (by decide) hl hu

private def offsets260 : List Nat := [3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 4, 17, 6, 7, 18, 21, 10, 11, 48, 13, 66, 31, 2, 3, 4, 31, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6]

private theorem block260 (n : Nat) (hl : 260 ≤ n) (hu : n < 324) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets260 260 n (by decide) hl hu

private def offsets324 : List Nat := [7, 18, 13, 10, 11, 18, 13, 18, 21, 2, 3, 4, 53, 6, 7, 2, 3, 4, 11, 6, 7, 52, 53, 10, 11, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 18, 21, 2, 3, 4, 13, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 2, 3, 4]

private theorem block324 (n : Nat) (hl : 324 ≤ n) (hu : n < 388) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets324 324 n (by decide) hl hu

private def offsets388 : List Nat := [21, 6, 7, 2, 3, 4, 11, 6, 7, 18, 31, 2, 3, 4, 13, 2, 3, 4, 17, 6, 7, 60, 13, 2, 3, 4, 13, 6, 7, 58, 17, 10, 11, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 2, 3, 4, 17, 6, 7, 2]

private theorem block388 (n : Nat) (hl : 388 ≤ n) (hu : n < 452) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets388 388 n (by decide) hl hu

private def offsets452 : List Nat := [3, 4, 11, 6, 7, 18, 37, 2, 3, 4, 13, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 18, 13, 10, 11, 18, 13, 2, 3, 4, 17, 6, 7, 48, 21, 2, 3, 4, 13, 2, 3, 4, 17, 6, 7, 60, 13, 2, 3, 4, 13, 2, 3, 4, 17, 6, 7, 2, 3, 4, 11, 6]

private theorem block452 (n : Nat) (hl : 452 ≤ n) (hu : n < 516) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets452 452 n (by decide) hl hu

private def offsets516 : List Nat := [7, 18, 31, 10, 11, 18, 13, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 48, 13, 46, 17, 18, 17, 18, 21, 2, 3, 4, 37, 6, 7, 2, 3, 4, 11, 6, 7, 46, 53, 10, 11, 2, 3, 4, 21, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 2]

private theorem block516 (n : Nat) (hl : 516 ≤ n) (hu : n < 580) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets516 516 n (by decide) hl hu

private def offsets580 : List Nat := [3, 4, 11, 6, 7, 64, 17, 10, 11, 2, 3, 4, 21, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 18, 13, 2, 3, 4, 17, 6, 7, 40, 21, 10, 11, 2]

private theorem block580 (n : Nat) (hl : 580 ≤ n) (hu : n < 644) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets580 580 n (by decide) hl hu

private def offsets644 : List Nat := [3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 60, 13, 2, 3, 4, 17, 2, 3, 4, 21, 6, 7, 2, 3, 4, 11, 6, 7, 18, 31, 2, 3, 4, 13, 6, 7, 40, 17, 10, 11, 2, 3, 4, 53, 6]

private theorem block644 (n : Nat) (hl : 644 ≤ n) (hu : n < 708) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets644 644 n (by decide) hl hu

private def offsets708 : List Nat := [7, 18, 37, 2, 3, 4, 13, 6, 7, 40, 17, 10, 11, 2, 3, 4, 41, 6, 7, 18, 37, 2, 3, 4, 13, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 2, 3, 4, 21, 6, 7, 18, 13, 2, 3, 4, 13, 6, 7, 2, 3, 4, 11, 2, 3, 4, 75, 6, 7, 18, 13, 2]

private theorem block708 (n : Nat) (hl : 708 ≤ n) (hu : n < 772) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets708 708 n (by decide) hl hu

private def offsets772 : List Nat := [3, 4, 13, 2, 3, 4, 17, 6, 7, 48, 13, 10, 11, 46, 13, 18, 31, 2, 3, 4, 31, 6, 7, 52, 53, 10, 11, 2, 3, 4, 41, 6, 7, 18, 37, 10, 11, 40, 13, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 2, 3, 4, 7, 2, 3, 2, 3, 4, 7, 6]

private theorem block772 (n : Nat) (hl : 772 ≤ n) (hu : n < 836) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets772 772 n (by decide) hl hu

private def offsets836 : List Nat := [7, 10, 11, 10, 11, 2, 3, 4, 17, 6, 7, 18, 21, 10, 11, 40, 13, 66, 31, 2, 3, 4, 31, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 18, 13, 10, 11, 18, 13, 18, 21, 2, 3, 4, 53, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 18, 13, 10, 11, 18]

private theorem block836 (n : Nat) (hl : 836 ≤ n) (hu : n < 900) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets836 836 n (by decide) hl hu

private def offsets900 : List Nat := [13, 18, 21, 40, 17, 18, 49, 48, 21, 2, 3, 4, 31, 2, 3, 4, 53, 6, 7, 60, 13, 2, 3, 4, 13, 6, 7, 40, 17, 10, 11, 2, 3, 4, 53, 6, 7, 18, 31, 2, 3, 4, 13, 2, 3, 4, 17, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 102, 21, 10]

private theorem block900 (n : Nat) (hl : 900 ≤ n) (hu : n < 964) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets900 900 n (by decide) hl hu

private def offsets964 : List Nat := [11, 18, 13, 48, 21, 2, 3, 4, 31, 2, 3, 4, 93, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 72, 21, 2, 3, 4, 13, 6, 7, 2, 3, 4, 11, 6, 7, 52, 53, 10, 11, 18, 13, 2, 3, 4, 17, 2, 3, 4, 21, 6, 7, 2, 3, 2, 3, 4, 7, 6]

private theorem block964 (n : Nat) (hl : 964 ≤ n) (hu : n < 1028) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets964 964 n (by decide) hl hu

private def offsets1028 : List Nat := [7, 10, 11, 10, 11, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 6, 7, 64, 17, 10, 11, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 6, 7, 46, 17, 10, 11, 18, 13, 52, 21, 46, 17, 18, 37, 2, 3, 4]

private theorem block1028 (n : Nat) (hl : 1028 ≤ n) (hu : n < 1092) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1028 1028 n (by decide) hl hu

private def offsets1092 : List Nat := [31, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 48, 21, 2, 3, 4, 13, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 40, 21, 10, 11, 18, 13, 40, 21, 48, 17, 18, 31, 40, 21, 48, 49, 2, 3, 2]

private theorem block1092 (n : Nat) (hl : 1092 ≤ n) (hu : n < 1156) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1092 1092 n (by decide) hl hu

private def offsets1156 : List Nat := [3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 4, 17, 6, 7, 18, 21, 2, 3, 4, 13, 6, 7, 70, 17, 10, 11, 2, 3, 4, 93, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 48, 21, 2, 3, 4, 13, 6, 7, 46, 17, 10, 11, 60, 13, 2, 3, 4, 17, 2]

private theorem block1156 (n : Nat) (hl : 1156 ≤ n) (hu : n < 1220) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1156 1156 n (by decide) hl hu

private def offsets1220 : List Nat := [3, 4, 21, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 6, 7, 52, 17, 10, 11, 18, 13, 2, 3, 4, 17, 6, 7, 40, 21, 10, 11, 2, 3, 4, 41, 6, 7, 18, 31, 10, 11, 40, 13, 60, 37, 46, 17, 18, 41, 2, 3, 2, 3, 4]

private theorem block1220 (n : Nat) (hl : 1220 ≤ n) (hu : n < 1284) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1220 1220 n (by decide) hl hu

private def offsets1284 : List Nat := [7, 2, 3, 4, 11, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 18, 13, 10, 11, 18, 13, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 6, 7, 46, 17, 10, 11, 18, 13, 40, 21, 40, 17, 18, 49, 40]

private theorem block1284 (n : Nat) (hl : 1284 ≤ n) (hu : n < 1348) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1284 1284 n (by decide) hl hu

private def offsets1348 : List Nat := [21, 46, 31, 48, 31, 46, 53, 48, 37, 60, 31, 40, 41, 40, 41, 2, 3, 4, 75, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 60, 21, 2, 3, 4, 13, 6, 7, 70, 17, 10, 11, 66, 13, 92, 75, 70, 17, 18, 73, 2, 3, 4, 31, 6, 7, 40, 41, 10, 11, 2]

private theorem block1348 (n : Nat) (hl : 1348 ≤ n) (hu : n < 1412) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1348 1348 n (by decide) hl hu

private def offsets1412 : List Nat := [3, 4, 41, 6, 7, 18, 37, 10, 11, 40, 13, 96, 117, 2, 3, 4, 109, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 18, 21, 2, 3, 4, 13, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 6, 7, 40, 17, 10, 11, 18, 13, 2, 3, 4]

private theorem block1412 (n : Nat) (hl : 1412 ≤ n) (hu : n < 1476) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1412 1412 n (by decide) hl hu

private def offsets1476 : List Nat := [17, 6, 7, 40, 21, 10, 11, 2, 3, 2, 3, 4, 7, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 18, 21, 10, 11, 18, 13, 2, 3, 4, 17, 6, 7, 48, 21, 10, 11, 40, 13, 2, 3, 4, 17, 6, 7, 48, 21, 2, 3, 4, 13, 6, 7, 40]

private theorem block1476 (n : Nat) (hl : 1476 ≤ n) (hu : n < 1540) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1476 1476 n (by decide) hl hu

private def offsets1540 : List Nat := [17, 10, 11, 60, 13, 2, 3, 4, 17, 6, 7, 2, 3, 4, 11, 2, 3, 4, 71, 6, 7, 2, 3, 4, 11, 6, 7, 18, 37, 2, 3, 4, 13, 2, 3, 4, 17, 6, 7, 48, 13, 2, 3, 4, 13, 2, 3, 4, 17, 6, 7, 48, 13, 10, 11, 46, 13, 18, 31, 2, 3, 4, 31, 2]

private theorem block1540 (n : Nat) (hl : 1540 ≤ n) (hu : n < 1604) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1540 1540 n (by decide) hl hu

private def offsets1604 : List Nat := [3, 4, 53, 6, 7, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 6, 7, 52, 17, 10, 11, 2, 3, 4, 21, 6, 7, 18, 37, 10, 11, 40, 13, 72, 31, 40, 17, 18, 37, 48, 21, 2, 3, 4, 41, 6, 7, 2, 3, 4]

private theorem block1604 (n : Nat) (hl : 1604 ≤ n) (hu : n < 1668) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1604 1604 n (by decide) hl hu

private def offsets1668 : List Nat := [11, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 18, 13, 46, 17, 18, 17, 18, 21, 52, 21, 64, 71, 66, 31, 2, 3, 4, 31, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 4, 17, 6, 7, 18, 21, 10, 11, 52, 13, 2, 3, 2, 3, 4, 7, 6, 7, 10]

private theorem block1668 (n : Nat) (hl : 1668 ≤ n) (hu : n < 1732) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1668 1668 n (by decide) hl hu

private def offsets1732 : List Nat := [11, 10, 11, 2, 3, 4, 17, 6, 7, 18, 21, 2, 3, 4, 13, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 46, 21, 10, 11, 18, 13, 40, 21, 52, 17, 18, 31, 2, 3, 4, 41, 6, 7, 2, 3, 4, 11, 2, 3, 2, 3, 4, 7, 6]

private theorem block1732 (n : Nat) (hl : 1732 ≤ n) (hu : n < 1796) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1732 1732 n (by decide) hl hu

private def offsets1796 : List Nat := [7, 10, 11, 10, 11, 18, 13, 2, 3, 4, 17, 6, 7, 100, 21, 10, 11, 2, 3, 4, 75, 6, 7, 18, 31, 10, 11, 40, 13, 2, 3, 4, 17, 6, 7, 48, 21, 2, 3, 4, 13, 6, 7, 52, 17, 10, 11, 60, 13, 58, 93, 46, 17, 2, 3, 4, 21, 6, 7, 66, 73, 10, 11, 48]

private theorem block1796 (n : Nat) (hl : 1796 ≤ n) (hu : n < 1860) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1796 1796 n (by decide) hl hu

private def offsets1860 : List Nat := [13, 60, 31, 2, 3, 4, 119, 6, 7, 2, 3, 4, 11, 2, 3, 2, 3, 4, 7, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 4, 17, 6, 7, 18, 21, 10, 11, 40, 13, 2, 3, 4, 17, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 48, 21, 10]

private theorem block1860 (n : Nat) (hl : 1860 ≤ n) (hu : n < 1924) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1860 1860 n (by decide) hl hu

private def offsets1924 : List Nat := [11, 18, 13, 48, 21, 40, 17, 18, 31, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 66, 13, 40, 17, 18, 17, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 92, 13, 52, 17, 18, 17, 18, 21, 40, 21, 40, 41, 2, 3, 4, 71, 6, 7, 2, 3, 4, 11, 6, 7, 140]

private theorem block1924 (n : Nat) (hl : 1924 ≤ n) (hu : n < 1988) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1924 1924 n (by decide) hl hu

private def offsets1988 : List Nat := [37, 2, 3, 4, 13, 6, 7, 2, 3, 4, 11, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 18, 13, 2, 3, 4, 13, 6, 7, 2, 3, 4, 11, 6, 7, 46, 53, 10, 11, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 4, 17, 6, 7, 18, 21, 10, 11, 40]

private theorem block1988 (n : Nat) (hl : 1988 ≤ n) (hu : n < 2052) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets1988 1988 n (by decide) hl hu

private def offsets2052 : List Nat := [13, 60, 37, 2, 3, 4, 31, 6, 7, 58, 75, 10, 11, 2, 3, 4, 41, 6, 7, 2, 3, 4, 11, 6, 7, 48, 49, 10, 11, 18, 13, 2, 3, 2, 3, 4, 7, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 4, 17, 6, 7, 18, 21, 10, 11, 48, 13, 2, 3, 2]

private theorem block2052 (n : Nat) (hl : 2052 ≤ n) (hu : n < 2116) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2052 2052 n (by decide) hl hu

private def offsets2116 : List Nat := [3, 4, 7, 6, 7, 10, 11, 10, 11, 72, 13, 40, 17, 18, 17, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 4, 17, 6, 7, 18, 21, 2, 3, 4, 13, 6, 7, 40, 17, 10, 11, 60, 13, 46, 93, 40, 17, 18]

private theorem block2116 (n : Nat) (hl : 2116 ≤ n) (hu : n < 2180) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2116 2116 n (by decide) hl hu

private def offsets2180 : List Nat := [37, 2, 3, 4, 31, 6, 7, 46, 75, 10, 11, 48, 13, 40, 41, 52, 17, 18, 37, 46, 21, 40, 41, 60, 73, 2, 3, 4, 71, 2, 3, 4, 71, 6, 7, 2, 3, 4, 11, 6, 7, 18, 81, 2, 3, 4, 13, 6, 7, 92, 17, 10, 11, 72, 13, 92, 75, 58, 17, 2, 3, 2, 3, 4]

private theorem block2180 (n : Nat) (hl : 2180 ≤ n) (hu : n < 2244) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2180 2180 n (by decide) hl hu

private def offsets2244 : List Nat := [7, 2, 3, 4, 11, 6, 7, 48, 13, 2, 3, 4, 13, 6, 7, 46, 17, 10, 11, 60, 13, 52, 53, 46, 17, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 60, 13, 2, 3, 4, 13, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 2, 3, 4, 21, 6, 7, 18, 13, 10]

private theorem block2244 (n : Nat) (hl : 2244 ≤ n) (hu : n < 2308) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2244 2244 n (by decide) hl hu

private def offsets2308 : List Nat := [11, 40, 13, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 72, 13, 52, 17, 18, 17, 18, 21, 58, 21, 40, 37, 2, 3, 4, 41, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 2, 3, 4, 17, 6, 7, 2, 3, 4, 11, 6, 7, 18, 73, 10, 11, 18, 13, 60]

private theorem block2308 (n : Nat) (hl : 2308 ≤ n) (hu : n < 2372) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2308 2308 n (by decide) hl hu

private def offsets2372 : List Nat := [21, 2, 3, 4, 37, 6, 7, 2, 3, 4, 11, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 2, 3, 4, 17, 6, 7, 2, 3, 4, 11, 6, 7, 18, 31, 10, 11, 18, 13, 2, 3, 4, 17, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 48, 21, 10, 11, 18]

private theorem block2372 (n : Nat) (hl : 2372 ≤ n) (hu : n < 2436) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2372 2372 n (by decide) hl hu

private def offsets2436 : List Nat := [13, 48, 21, 2, 3, 4, 31, 2, 3, 4, 53, 6, 7, 2, 3, 4, 11, 6, 7, 18, 73, 10, 11, 18, 13, 2, 3, 4, 17, 6, 7, 96, 21, 2, 3, 4, 13, 6, 7, 2, 3, 4, 11, 2, 3, 4, 41, 6, 7, 18, 13, 10, 11, 48, 13, 18, 75, 46, 17, 18, 37, 60, 21, 40]

private theorem block2436 (n : Nat) (hl : 2436 ≤ n) (hu : n < 2500) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2436 2436 n (by decide) hl hu

private def offsets2500 : List Nat := [41, 60, 85, 66, 31, 2, 3, 4, 31, 6, 7, 52, 53, 10, 11, 48, 13, 40, 41, 46, 17, 18, 49, 2, 3, 4, 49, 6, 7, 52, 53, 10, 11, 2, 3, 4, 119, 6, 7, 18, 37, 2, 3, 4, 13, 2, 3, 4, 17, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 6]

private theorem block2500 (n : Nat) (hl : 2500 ≤ n) (hu : n < 2564) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2500 2500 n (by decide) hl hu

private def offsets2564 : List Nat := [7, 92, 17, 10, 11, 18, 13, 40, 21, 52, 17, 18, 37, 46, 21, 40, 31, 2, 3, 4, 41, 6, 7, 48, 31, 10, 11, 40, 13, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 48, 13, 58, 17, 18, 17, 2, 3, 4, 21, 6, 7, 60, 75, 2, 3, 4, 13, 2, 3, 4, 17, 6]

private theorem block2564 (n : Nat) (hl : 2564 ≤ n) (hu : n < 2628) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2564 2564 n (by decide) hl hu

private def offsets2628 : List Nat := [7, 72, 13, 10, 11, 40, 13, 2, 3, 4, 17, 6, 7, 48, 21, 10, 11, 52, 13, 96, 31, 2, 3, 4, 31, 6, 7, 46, 117, 10, 11, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 92, 13, 2, 3, 4, 13, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 2, 3, 2]

private theorem block2628 (n : Nat) (hl : 2628 ≤ n) (hu : n < 2692) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2628 2628 n (by decide) hl hu

private def offsets2692 : List Nat := [3, 4, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 18, 21, 2, 3, 4, 13, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 6, 7, 40, 17, 10, 11, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 4, 17, 6, 7, 18, 21, 2, 3, 4, 13, 2]

private theorem block2692 (n : Nat) (hl : 2692 ≤ n) (hu : n < 2756) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2692 2692 n (by decide) hl hu

private def offsets2756 : List Nat := [3, 4, 17, 6, 7, 48, 13, 10, 11, 46, 13, 18, 37, 2, 3, 4, 31, 6, 7, 46, 93, 10, 11, 2, 3, 4, 41, 6, 7, 18, 37, 10, 11, 40, 13, 2, 3, 2, 3, 4, 7, 6, 7, 2, 3, 4, 11, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 18, 13, 40, 17, 18]

private theorem block2756 (n : Nat) (hl : 2756 ≤ n) (hu : n < 2820) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2756 2756 n (by decide) hl hu

private def offsets2820 : List Nat := [17, 2, 3, 4, 21, 6, 7, 60, 31, 10, 11, 40, 13, 66, 31, 2, 3, 4, 37, 2, 3, 4, 41, 6, 7, 2, 3, 4, 11, 6, 7, 18, 49, 2, 3, 4, 13, 6, 7, 2, 3, 4, 11, 2, 3, 4, 75, 6, 7, 18, 13, 10, 11, 40, 13, 18, 73, 40, 17, 18, 37, 2, 3, 4]

private theorem block2820 (n : Nat) (hl : 2820 ≤ n) (hu : n < 2884) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2820 2820 n (by decide) hl hu

private def offsets2884 : List Nat := [41, 6, 7, 96, 31, 2, 3, 4, 13, 6, 7, 52, 17, 10, 11, 2, 3, 4, 41, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 4, 11, 6, 7, 60, 21, 2, 3, 4, 13, 6, 7, 46, 17, 10, 11, 2, 3, 4, 53, 6, 7, 18, 49, 10, 11, 52, 13, 2, 3, 4, 17, 6, 7, 60]

private theorem block2884 (n : Nat) (hl : 2884 ≤ n) (hu : n < 2948) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2884 2884 n (by decide) hl hu

private def offsets2948 : List Nat := [21, 10, 11, 48, 13, 66, 37, 2, 3, 4, 31, 2, 3, 4, 53, 6, 7, 2, 3, 4, 11, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 66, 13, 46, 17, 18, 17, 18, 21, 52, 21, 40, 31, 92, 93, 40, 41, 46, 31]

private theorem block2948 (n : Nat) (hl : 2948 ≤ n) (hu : n < 3001) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k :=
  extractBlock offsets2948 2948 n (by decide) hl hu

theorem cover (n : Nat) (hlo : 3 < n) (hhi : n ≤ 3000) :
    ∃ p k : Nat, p.Prime ∧ k ∈ goodOffsets ∧ n = p + k := by

  by_cases h1476 : n < 1476
  ·
    by_cases h708 : n < 708
    ·
      by_cases h324 : n < 324
      ·
        by_cases h132 : n < 132
        ·
          by_cases h68 : n < 68
          ·
            exact block4 n (by omega) (by omega)
          ·
            exact block68 n (by omega) (by omega)
        ·
          by_cases h196 : n < 196
          ·
            exact block132 n (by omega) (by omega)
          ·
            by_cases h260 : n < 260
            ·
              exact block196 n (by omega) (by omega)
            ·
              exact block260 n (by omega) (by omega)
      ·
        by_cases h516 : n < 516
        ·
          by_cases h388 : n < 388
          ·
            exact block324 n (by omega) (by omega)
          ·
            by_cases h452 : n < 452
            ·
              exact block388 n (by omega) (by omega)
            ·
              exact block452 n (by omega) (by omega)
        ·
          by_cases h580 : n < 580
          ·
            exact block516 n (by omega) (by omega)
          ·
            by_cases h644 : n < 644
            ·
              exact block580 n (by omega) (by omega)
            ·
              exact block644 n (by omega) (by omega)
    ·
      by_cases h1092 : n < 1092
      ·
        by_cases h900 : n < 900
        ·
          by_cases h772 : n < 772
          ·
            exact block708 n (by omega) (by omega)
          ·
            by_cases h836 : n < 836
            ·
              exact block772 n (by omega) (by omega)
            ·
              exact block836 n (by omega) (by omega)
        ·
          by_cases h964 : n < 964
          ·
            exact block900 n (by omega) (by omega)
          ·
            by_cases h1028 : n < 1028
            ·
              exact block964 n (by omega) (by omega)
            ·
              exact block1028 n (by omega) (by omega)
      ·
        by_cases h1284 : n < 1284
        ·
          by_cases h1156 : n < 1156
          ·
            exact block1092 n (by omega) (by omega)
          ·
            by_cases h1220 : n < 1220
            ·
              exact block1156 n (by omega) (by omega)
            ·
              exact block1220 n (by omega) (by omega)
        ·
          by_cases h1348 : n < 1348
          ·
            exact block1284 n (by omega) (by omega)
          ·
            by_cases h1412 : n < 1412
            ·
              exact block1348 n (by omega) (by omega)
            ·
              exact block1412 n (by omega) (by omega)
  ·
    by_cases h2244 : n < 2244
    ·
      by_cases h1860 : n < 1860
      ·
        by_cases h1668 : n < 1668
        ·
          by_cases h1540 : n < 1540
          ·
            exact block1476 n (by omega) (by omega)
          ·
            by_cases h1604 : n < 1604
            ·
              exact block1540 n (by omega) (by omega)
            ·
              exact block1604 n (by omega) (by omega)
        ·
          by_cases h1732 : n < 1732
          ·
            exact block1668 n (by omega) (by omega)
          ·
            by_cases h1796 : n < 1796
            ·
              exact block1732 n (by omega) (by omega)
            ·
              exact block1796 n (by omega) (by omega)
      ·
        by_cases h2052 : n < 2052
        ·
          by_cases h1924 : n < 1924
          ·
            exact block1860 n (by omega) (by omega)
          ·
            by_cases h1988 : n < 1988
            ·
              exact block1924 n (by omega) (by omega)
            ·
              exact block1988 n (by omega) (by omega)
        ·
          by_cases h2116 : n < 2116
          ·
            exact block2052 n (by omega) (by omega)
          ·
            by_cases h2180 : n < 2180
            ·
              exact block2116 n (by omega) (by omega)
            ·
              exact block2180 n (by omega) (by omega)
    ·
      by_cases h2628 : n < 2628
      ·
        by_cases h2436 : n < 2436
        ·
          by_cases h2308 : n < 2308
          ·
            exact block2244 n (by omega) (by omega)
          ·
            by_cases h2372 : n < 2372
            ·
              exact block2308 n (by omega) (by omega)
            ·
              exact block2372 n (by omega) (by omega)
        ·
          by_cases h2500 : n < 2500
          ·
            exact block2436 n (by omega) (by omega)
          ·
            by_cases h2564 : n < 2564
            ·
              exact block2500 n (by omega) (by omega)
            ·
              exact block2564 n (by omega) (by omega)
      ·
        by_cases h2820 : n < 2820
        ·
          by_cases h2692 : n < 2692
          ·
            exact block2628 n (by omega) (by omega)
          ·
            by_cases h2756 : n < 2756
            ·
              exact block2692 n (by omega) (by omega)
            ·
              exact block2756 n (by omega) (by omega)
        ·
          by_cases h2884 : n < 2884
          ·
            exact block2820 n (by omega) (by omega)
          ·
            by_cases h2948 : n < 2948
            ·
              exact block2884 n (by omega) (by omega)
            ·
              exact block2948 n (by omega) (by omega)


end A242802Certificate

theorem OMA.solution : OMA.R_oeis_a242802_R1.H1 := by
  intro n hlo hhi
  obtain ⟨p, k, hp, hk, hn⟩ := A242802Certificate.cover n hlo hhi
  have hgood := A242802Certificate.good_of_mem hk
  have hkpos : 1 ≤ k := hgood.1
  refine ⟨p, hp, ?_, ?_⟩
  · omega
  · have hsub : n - p = k := by omega
    simpa only [hsub] using hgood
