import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.PhaseArithmetic
import FleetResearch.W23.A401119.PhaseField
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). General simultaneous CRT phases and the unconditional three-seed restriction for every dimension divisible by 24. Unreferenced lemmas are absent; each present declaration is individually guarded. -/

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem gf256_symbolic_basis : ∃ b t : GaloisField 2 8,
    b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 ∧ t ^ 2 + t = b := by
  obtain ⟨b, hb1, hb5⟩ := exists_nontrivial_fifth_root_256
  have hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 := by
    have h : (b - 1) * (b ^ 4 + b ^ 3 + b ^ 2 + b + 1) = 0 := by
      calc
        _ = b ^ 5 - 1 := by ring
        _ = 0 := by rw [hb5, sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hb1)
  have hfixed : b ^ (2 ^ 4) = b := by
    calc
      _ = (b ^ 5) ^ 3 * b := by ring
      _ = b := by rw [hb5, one_pow, one_mul]
  obtain ⟨t, ht⟩ := (galoisField_artinSchreier_iff (n := 8) (by decide) b).mpr
    (asTraceSum_double_of_fixed (m := 4) hfixed)
  exact ⟨b, t, hb, ht⟩

theorem six_fiber_of_three_pairs {K : Type*} [Field K] [CharP K 2] [Finite K]
    (d : ℕ) (y r s t : K)
    (hr : (r + 1) ^ d + r ^ d = y) (hs : (s + 1) ^ d + s ^ d = y)
    (ht : (t + 1) ^ d + t ^ d = y)
    (hrs : r ^ 2 + r ≠ s ^ 2 + s) (hrt : r ^ 2 + r ≠ t ^ 2 + t)
    (hst : s ^ 2 + s ≠ t ^ 2 + t) : 6 ≤ (differenceFiber d (1 : K) y).ncard := by
  classical
  let p := fun x : K => x ^ 2 + x
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hflip (x : K) : p (x + 1) = p x := by
    dsimp only [p]
    linear_combination (x + 1) * hchar
  have hself (x : K) : x ≠ x + 1 := by
    intro he
    exact zero_ne_one (add_left_cancel ((add_zero x).trans he))
  have hpairs (x y : K) (h : p x ≠ p y) :
      x ≠ y ∧ x ≠ y + 1 ∧ x + 1 ≠ y ∧ x + 1 ≠ y + 1 := by
    refine ⟨fun he => h (congrArg p he), fun he => h ((congrArg p he).trans (hflip y)),
      fun he => h ((hflip x).symm.trans (congrArg p he)), ?_⟩
    exact fun he => h ((hflip x).symm.trans ((congrArg p he).trans (hflip y)))
  obtain ⟨h02, h03, h12, h13⟩ := hpairs r s hrs
  obtain ⟨h04, h05, h14, h15⟩ := hpairs r t hrt
  obtain ⟨h24, h25, h34, h35⟩ := hpairs s t hst
  have h0 : r ∉ ({r + 1, s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself r, h02, h03, h04, h05⟩
  have h1 : r + 1 ∉ ({s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have h2 : s ∉ ({s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself s, h24, h25⟩
  have h3 : s + 1 ∉ ({t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({r, r + 1, s, s + 1, t, t + 1} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_insert_of_notMem h2, Set.ncard_insert_of_notMem h3, Set.ncard_pair (hself t)]
  have hswap (x : K) (h : (x + 1) ^ d + x ^ d = y) :
      ((x + 1) + 1) ^ d + (x + 1) ^ d = y := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact h
  have hsub : ({r, r + 1, s, s + 1, t, t + 1} : Set K) ⊆ differenceFiber d 1 y := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr
    · exact hswap r hr
    · exact hs
    · exact hswap s hs
    · exact ht
    · exact hswap t ht
  rw [← hsize]
  exact Set.ncard_le_ncard hsub

theorem six_le_diffUnif_eight_seven : 6 ≤ diffUnif 8 7 := by
  obtain ⟨b, t, hb, ht⟩ := gf256_symbolic_basis
  have hchar : (2 : GaloisField 2 8) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : GaloisField 2 8))
  have hneq {u v c : GaloisField 2 8} (h : (u - v) * c = 1) : u ≠ v := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hfac (u : GaloisField 2 8) : u ^ 7 = u ^ (2 ^ 2) * u ^ (2 ^ 1) * u := by ring
  have hsplit (u : GaloisField 2 8) : (u + 1) ^ 7 + u ^ 7 = (u ^ (2 ^ 2) + 1) * (u ^ (2 ^ 1) + 1) * (u + 1) + u ^ (2 ^ 2) * u ^ (2 ^ 1) * u := by
    rw [hfac (u + 1), hfac u]
    simp only [add_pow_char_pow, one_pow]
  refine le_trans ?_ (ncard_differenceFiber_le_diffUnif 8 7 1 (b * t + t + b ^ 2) one_ne_zero)
  apply six_fiber_of_three_pairs 7 (b * t + t + b ^ 2) (b * t) (b ^ 2 * t + b) (b ^ 2 * t + b * t + b)
  · have s1 : (b * t) ^ 2 = (b ^ 2 * t + b ^ 3) := by
      linear_combination (b ^ 2) * ht + (-b ^ 2 * t) * hchar
    have s2 : (b * t) ^ 4 = (b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) := by
      calc
        _ = ((b * t) ^ 2) ^ 2 := pow_mul (b * t) 2 2
        _ = (b ^ 2 * t + b ^ 3) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 4) * ht + (2 * b * t - 3 * t + b ^ 2 - 1) * hb + (t) * hchar
    calc
      _ = ((b * t) ^ (2 ^ 2) + 1) * ((b * t) ^ (2 ^ 1) + 1) * ((b * t) + 1) + ((b * t) ^ (2 ^ 2)) * ((b * t) ^ (2 ^ 1)) * (b * t) := hsplit (b * t)
      _ = ((b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) + 1) * ((b ^ 2 * t + b ^ 3) + 1) * ((b * t) + 1) + (b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) * (b ^ 2 * t + b ^ 3) * (b * t) := by rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s2, s1]
      _ = _ := by linear_combination (2 * b ^ 6 * t + 2 * b ^ 5 * t + 2 * b ^ 4 * t + 2 * b ^ 3 * t + 2 * b ^ 7 + b ^ 5 + 4 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + b) * ht + (3 * b ^ 2 * t + b * t - 2 * t + 2 * b ^ 4 - 2 * b ^ 3 + b ^ 2 + 3 * b) * hb + (-b ^ 3 * t + b * t + t + b ^ 3 - 2 * b ^ 2 - b + 1) * hchar
  · have s1 : (b ^ 2 * t + b) ^ 2 = (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) := by
      linear_combination (b ^ 4) * ht + (-t + b - 1) * hb + (b ^ 3 * t) * hchar
    have s2 : (b ^ 2 * t + b) ^ 4 = (b ^ 3 * t + 1) := by
      calc
        _ = ((b ^ 2 * t + b) ^ 2) ^ 2 := pow_mul (b ^ 2 * t + b) 2 2
        _ = (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 6 + 2 * b ^ 5 + 3 * b ^ 4 + 4 * b ^ 3 + 3 * b ^ 2 + 2 * b + 1) * ht + (-b ^ 2 * t + b * t - t + b ^ 3 + b ^ 2 + b + 2) * hb + (b ^ 2 * t + t - b ^ 3 - b - 1) * hchar
    calc
      _ = ((b ^ 2 * t + b) ^ (2 ^ 2) + 1) * ((b ^ 2 * t + b) ^ (2 ^ 1) + 1) * ((b ^ 2 * t + b) + 1) + ((b ^ 2 * t + b) ^ (2 ^ 2)) * ((b ^ 2 * t + b) ^ (2 ^ 1)) * (b ^ 2 * t + b) := hsplit (b ^ 2 * t + b)
      _ = ((b ^ 3 * t + 1) + 1) * ((b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) + 1) * ((b ^ 2 * t + b) + 1) + (b ^ 3 * t + 1) * (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) * (b ^ 2 * t + b) := by rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s2, s1]
      _ = _ := by linear_combination (2 * b ^ 8 * t + 2 * b ^ 7 * t + 2 * b ^ 6 * t + 2 * b ^ 5 * t - 2 * b ^ 8 + 2 * b ^ 7 + b ^ 6 + 7 * b ^ 5 + 6 * b ^ 4 + 4 * b ^ 3 + 3 * b ^ 2) * ht + (2 * b ^ 5 * t + 2 * b ^ 4 * t - 4 * b ^ 3 * t + 3 * b ^ 2 * t - 9 * b * t + 11 * t - 2 * b ^ 5 + 4 * b ^ 4 - b ^ 3 + 6 * b ^ 2 - b - 4) * hb + (b ^ 3 * t + b ^ 2 * t + b * t - 5 * t + 3 * b ^ 3 + 5 * b + 4) * hchar
  · have s1 : (b ^ 2 * t + b * t + b) ^ 2 = (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) := by
      linear_combination (b ^ 4 + 2 * b ^ 3 + b ^ 2) * ht + (-t + b + 1) * hb + (b ^ 2 * t - b ^ 3 - b ^ 2 - b - 1) * hchar
    have s2 : (b ^ 2 * t + b * t + b) ^ 4 = (b ^ 2 * t + b * t + t + b) := by
      calc
        _ = ((b ^ 2 * t + b * t + b) ^ 2) ^ 2 := pow_mul (b ^ 2 * t + b * t + b) 2 2
        _ = (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 6 + 2 * b ^ 4 + 2 * b ^ 3 + b ^ 2 + 2 * b + 1) * ht + (b ^ 2 * t + b * t - 2 * t + b ^ 3 + 3 * b - 1) * hb + (2 * b ^ 3 * t + t + b ^ 2 - b + 1) * hchar
    calc
      _ = ((b ^ 2 * t + b * t + b) ^ (2 ^ 2) + 1) * ((b ^ 2 * t + b * t + b) ^ (2 ^ 1) + 1) * ((b ^ 2 * t + b * t + b) + 1) + ((b ^ 2 * t + b * t + b) ^ (2 ^ 2)) * ((b ^ 2 * t + b * t + b) ^ (2 ^ 1)) * (b ^ 2 * t + b * t + b) := hsplit (b ^ 2 * t + b * t + b)
      _ = ((b ^ 2 * t + b * t + t + b) + 1) * ((b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) + 1) * ((b ^ 2 * t + b * t + b) + 1) + (b ^ 2 * t + b * t + t + b) * (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) * (b ^ 2 * t + b * t + b) := by rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s2, s1]
      _ = _ := by linear_combination (2 * b ^ 7 * t + 4 * b ^ 6 * t + 6 * b ^ 5 * t + 8 * b ^ 4 * t + 8 * b ^ 3 * t + 6 * b ^ 2 * t + 2 * b * t + 6 * b ^ 6 + 8 * b ^ 5 + 9 * b ^ 4 + 11 * b ^ 3 + 10 * b ^ 2 + 6 * b + 1) * ht + (2 * b ^ 4 * t + 2 * b ^ 3 * t + 8 * b * t - t + 6 * b ^ 3 + 2 * b ^ 2 + 3 * b + 4) * hb + (-2 * b * t + t - b ^ 3 - b - 1) * hchar
  · apply hneq (c := b ^ 2 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 6 * t - b ^ 5 * t + b ^ 3 * t + b ^ 2 * t - b ^ 7 + b ^ 6 - b ^ 5 - 3 * b ^ 4 - 2 * b ^ 3 - b ^ 2 + b) * ht + (-4 * b ^ 2 * t + 4 * b * t + 2 * t - b ^ 4 + 2 * b ^ 3 - 2 * b ^ 2 - 3 * b + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - 4 * b * t - t + 2 * b ^ 2 + b - 1) * hchar
  · apply hneq (c := t + b ^ 3 + b)
    linear_combination (-b ^ 4 * t - 2 * b ^ 3 * t - b ^ 7 - 2 * b ^ 6 - b ^ 5 - b ^ 4 - 3 * b ^ 2) * ht + (b ^ 3 * t - b ^ 2 * t - 3 * b * t - b ^ 4 - b ^ 3 + b ^ 2 - b + 1) * hb + (3 * b ^ 2 * t + b * t - 2 * b ^ 3 - b ^ 2 - 1) * hchar
  · apply hneq (c := b ^ 3 * t + b * t + t + b ^ 2 + 1)
    linear_combination (-2 * b ^ 6 * t - b ^ 5 * t - 2 * b ^ 4 * t - 3 * b ^ 3 * t - b ^ 2 * t + 2 * b ^ 6 - 3 * b ^ 5 - b ^ 3 - 3 * b ^ 2 - b) * ht + (-2 * b ^ 3 * t - b ^ 2 * t + 4 * b * t - 6 * t + 2 * b ^ 3 - 5 * b ^ 2 + 3 * b - 1) * hb + (2 * b ^ 3 * t + 2 * b ^ 2 * t + b * t + 3 * t - b ^ 3 + b ^ 2 - b) * hchar

theorem six_le_diffUnif_eight_eleven : 6 ≤ diffUnif 8 11 := by
  obtain ⟨b, t, hb, ht⟩ := gf256_symbolic_basis
  have hchar : (2 : GaloisField 2 8) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : GaloisField 2 8))
  have hneq {u v c : GaloisField 2 8} (h : (u - v) * c = 1) : u ≠ v := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hfac (u : GaloisField 2 8) : u ^ 11 = u ^ (2 ^ 3) * u ^ (2 ^ 1) * u := by ring
  have hsplit (u : GaloisField 2 8) : (u + 1) ^ 11 + u ^ 11 = (u ^ (2 ^ 3) + 1) * (u ^ (2 ^ 1) + 1) * (u + 1) + u ^ (2 ^ 3) * u ^ (2 ^ 1) * u := by
    rw [hfac (u + 1), hfac u]
    simp only [add_pow_char_pow, one_pow]
  refine le_trans ?_ (ncard_differenceFiber_le_diffUnif 8 11 1 (b + 1) one_ne_zero)
  apply six_fiber_of_three_pairs 11 (b + 1) (b ^ 2) (t + b ^ 3) (t + b ^ 3 + b)
  · have s1 : (b ^ 2) ^ 2 = (b ^ 3 + b ^ 2 + b + 1) := by
      linear_combination (1) * hb + (-b ^ 3 - b ^ 2 - b - 1) * hchar
    have s2 : (b ^ 2) ^ 4 = (b ^ 3) := by
      calc
        _ = ((b ^ 2) ^ 2) ^ 2 := pow_mul (b ^ 2) 2 2
        _ = (b ^ 3 + b ^ 2 + b + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 2 + b + 1) * hb
    have s3 : (b ^ 2) ^ 8 = (b) := by
      calc
        _ = ((b ^ 2) ^ 4) ^ 2 := pow_mul (b ^ 2) 4 2
        _ = (b ^ 3) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (b ^ 2 - b) * hb
    calc
      _ = ((b ^ 2) ^ (2 ^ 3) + 1) * ((b ^ 2) ^ (2 ^ 1) + 1) * ((b ^ 2) + 1) + ((b ^ 2) ^ (2 ^ 3)) * ((b ^ 2) ^ (2 ^ 1)) * (b ^ 2) := hsplit (b ^ 2)
      _ = ((b) + 1) * ((b ^ 3 + b ^ 2 + b + 1) + 1) * ((b ^ 2) + 1) + (b) * (b ^ 3 + b ^ 2 + b + 1) * (b ^ 2) := by rw [show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s3, s1]
      _ = _ := by linear_combination (2 * b ^ 2 + b + 1) * hb + (b ^ 3) * hchar
  · have s1 : (t + b ^ 3) ^ 2 = (t) := by
      linear_combination (1) * ht + (b ^ 2 - b) * hb + (b ^ 3 * t - t + b) * hchar
    have s2 : (t + b ^ 3) ^ 4 = (t + b) := by
      calc
        _ = ((t + b ^ 3) ^ 2) ^ 2 := pow_mul (t + b ^ 3) 2 2
        _ = (t) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (1) * ht + (-t) * hchar
    have s3 : (t + b ^ 3) ^ 8 = (t + b ^ 2 + b) := by
      calc
        _ = ((t + b ^ 3) ^ 4) ^ 2 := pow_mul (t + b ^ 3) 4 2
        _ = (t + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (1) * ht + (b * t - t) * hchar
    calc
      _ = ((t + b ^ 3) ^ (2 ^ 3) + 1) * ((t + b ^ 3) ^ (2 ^ 1) + 1) * ((t + b ^ 3) + 1) + ((t + b ^ 3) ^ (2 ^ 3)) * ((t + b ^ 3) ^ (2 ^ 1)) * (t + b ^ 3) := hsplit (t + b ^ 3)
      _ = ((t + b ^ 2 + b) + 1) * ((t) + 1) * ((t + b ^ 3) + 1) + (t + b ^ 2 + b) * (t) * (t + b ^ 3) := by rw [show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s3, s1]
      _ = _ := by linear_combination (2 * t + 2 * b ^ 3 + 2 * b ^ 2 + 2 * b + 1) * ht + (2 * b * t + b + 2) * hb + (-b ^ 3 * t - b ^ 2 * t + t - b - 1) * hchar
  · have s1 : (t + b ^ 3 + b) ^ 2 = (t + b ^ 2) := by
      linear_combination (1) * ht + (b ^ 2 - b + 2) * hb + (b ^ 3 * t + b * t - t - b ^ 3 - b ^ 2 - 1) * hchar
    have s2 : (t + b ^ 3 + b) ^ 4 = (t + b ^ 3 + b ^ 2 + 1) := by
      calc
        _ = ((t + b ^ 3 + b) ^ 2) ^ 2 := pow_mul (t + b ^ 3 + b) 2 2
        _ = (t + b ^ 2) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (1) * ht + (1) * hb + (b ^ 2 * t - t - b ^ 3 - b ^ 2 - 1) * hchar
    have s3 : (t + b ^ 3 + b) ^ 8 = (t + b ^ 3 + b ^ 2 + b) := by
      calc
        _ = ((t + b ^ 3 + b) ^ 4) ^ 2 := pow_mul (t + b ^ 3 + b) 4 2
        _ = (t + b ^ 3 + b ^ 2 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (1) * ht + (b ^ 2 + b - 1) * hb + (b ^ 3 * t + b ^ 2 * t + 1) * hchar
    calc
      _ = ((t + b ^ 3 + b) ^ (2 ^ 3) + 1) * ((t + b ^ 3 + b) ^ (2 ^ 1) + 1) * ((t + b ^ 3 + b) + 1) + ((t + b ^ 3 + b) ^ (2 ^ 3)) * ((t + b ^ 3 + b) ^ (2 ^ 1)) * (t + b ^ 3 + b) := hsplit (t + b ^ 3 + b)
      _ = ((t + b ^ 3 + b ^ 2 + b) + 1) * ((t + b ^ 2) + 1) * ((t + b ^ 3 + b) + 1) + (t + b ^ 3 + b ^ 2 + b) * (t + b ^ 2) * (t + b ^ 3 + b) := by rw [show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s3, s1]
      _ = _ := by linear_combination (2 * t + 4 * b ^ 3 + 4 * b ^ 2 + 4 * b + 1) * ht + (2 * b ^ 2 * t + 4 * b * t + 2 * b ^ 4 + 3 * b ^ 2 + 4) * hb + (-2 * b ^ 2 * t - b * t + t + b ^ 3 - b - 2) * hchar
  · apply hneq (c := b ^ 3 + b)
    linear_combination (-b ^ 3 - b) * ht + (-2 * b ^ 2 * t + 2 * b * t - 2 * t - b ^ 5 + b ^ 4 - b ^ 2 + 3 * b - 5) * hb + (b ^ 3 * t + b ^ 2 * t + t + 2 * b ^ 3 + b ^ 2 + b + 2) * hchar
  · apply hneq (c := b ^ 2 + b)
    linear_combination (-b ^ 2 - b) * ht + (-2 * b * t - b ^ 4 - b + 1) * hb + (b * t - b ^ 3 - b ^ 2 - 1) * hchar
  · apply hneq (c := b ^ 2 + 1)
    linear_combination (-2 * b ^ 2 + 2 * b - 3) * hb + (-b ^ 3 * t - b * t + b ^ 3 + b ^ 2 + 1) * hchar

theorem six_le_diffUnif_eight_fortythree : 6 ≤ diffUnif 8 43 := by
  obtain ⟨b, t, hb, ht⟩ := gf256_symbolic_basis
  have hchar : (2 : GaloisField 2 8) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : GaloisField 2 8))
  have hneq {u v c : GaloisField 2 8} (h : (u - v) * c = 1) : u ≠ v := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hfac (u : GaloisField 2 8) : u ^ 43 = u ^ (2 ^ 5) * u ^ (2 ^ 3) * u ^ (2 ^ 1) * u := by ring
  have hsplit (u : GaloisField 2 8) : (u + 1) ^ 43 + u ^ 43 = (u ^ (2 ^ 5) + 1) * (u ^ (2 ^ 3) + 1) * (u ^ (2 ^ 1) + 1) * (u + 1) + u ^ (2 ^ 5) * u ^ (2 ^ 3) * u ^ (2 ^ 1) * u := by
    rw [hfac (u + 1), hfac u]
    simp only [add_pow_char_pow, one_pow]
  refine le_trans ?_ (ncard_differenceFiber_le_diffUnif 8 43 1 (1) one_ne_zero)
  apply six_fiber_of_three_pairs 43 (1) (0) (t) (t + b ^ 3)
  · norm_num
  · have s1 : (t) ^ 2 = (t + b) := by
      linear_combination (1) * ht + (-t) * hchar
    have s2 : (t) ^ 4 = (t + b ^ 2 + b) := by
      calc
        _ = ((t) ^ 2) ^ 2 := pow_mul (t) 2 2
        _ = (t + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (1) * ht + (b * t - t) * hchar
    have s3 : (t) ^ 8 = (t + b ^ 3 + 1) := by
      calc
        _ = ((t) ^ 4) ^ 2 := pow_mul (t) 4 2
        _ = (t + b ^ 2 + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (1) * ht + (1) * hb + (b ^ 2 * t + b * t - t - 1) * hchar
    have s4 : (t) ^ 16 = (t + 1) := by
      calc
        _ = ((t) ^ 8) ^ 2 := pow_mul (t) 8 2
        _ = (t + b ^ 3 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s3
        _ = _ := by linear_combination (1) * ht + (b ^ 2 - b) * hb + (b ^ 3 * t + b ^ 3 + b) * hchar
    have s5 : (t) ^ 32 = (t + b + 1) := by
      calc
        _ = ((t) ^ 16) ^ 2 := pow_mul (t) 16 2
        _ = (t + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s4
        _ = _ := by linear_combination (1) * ht
    calc
      _ = ((t) ^ (2 ^ 5) + 1) * ((t) ^ (2 ^ 3) + 1) * ((t) ^ (2 ^ 1) + 1) * ((t) + 1) + ((t) ^ (2 ^ 5)) * ((t) ^ (2 ^ 3)) * ((t) ^ (2 ^ 1)) * (t) := hsplit (t)
      _ = ((t + b + 1) + 1) * ((t + b ^ 3 + 1) + 1) * ((t + b) + 1) * ((t) + 1) + (t + b + 1) * (t + b ^ 3 + 1) * (t + b) * (t) := by rw [show (2 : ℕ) ^ 5 = 32 by decide, show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s5, s3, s1]
      _ = _ := by linear_combination (2 * t ^ 2 + 2 * b ^ 3 * t + 4 * b * t + 6 * t + 4 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + 10 * b + 8) * ht + (2 * b * t + 2 * t + 5 * b + 1) * hb + (-b ^ 3 * t + b ^ 2 * t + 3 * b * t + t - b ^ 3 + 3 * b ^ 2 + 4 * b + 1) * hchar
  · have s1 : (t + b ^ 3) ^ 2 = (t) := by
      linear_combination (1) * ht + (b ^ 2 - b) * hb + (b ^ 3 * t - t + b) * hchar
    have s2 : (t + b ^ 3) ^ 4 = (t + b) := by
      calc
        _ = ((t + b ^ 3) ^ 2) ^ 2 := pow_mul (t + b ^ 3) 2 2
        _ = (t) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (1) * ht + (-t) * hchar
    have s3 : (t + b ^ 3) ^ 8 = (t + b ^ 2 + b) := by
      calc
        _ = ((t + b ^ 3) ^ 4) ^ 2 := pow_mul (t + b ^ 3) 4 2
        _ = (t + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s2
        _ = _ := by linear_combination (1) * ht + (b * t - t) * hchar
    have s4 : (t + b ^ 3) ^ 16 = (t + b ^ 3 + 1) := by
      calc
        _ = ((t + b ^ 3) ^ 8) ^ 2 := pow_mul (t + b ^ 3) 8 2
        _ = (t + b ^ 2 + b) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s3
        _ = _ := by linear_combination (1) * ht + (1) * hb + (b ^ 2 * t + b * t - t - 1) * hchar
    have s5 : (t + b ^ 3) ^ 32 = (t + 1) := by
      calc
        _ = ((t + b ^ 3) ^ 16) ^ 2 := pow_mul (t + b ^ 3) 16 2
        _ = (t + b ^ 3 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s4
        _ = _ := by linear_combination (1) * ht + (b ^ 2 - b) * hb + (b ^ 3 * t + b ^ 3 + b) * hchar
    calc
      _ = ((t + b ^ 3) ^ (2 ^ 5) + 1) * ((t + b ^ 3) ^ (2 ^ 3) + 1) * ((t + b ^ 3) ^ (2 ^ 1) + 1) * ((t + b ^ 3) + 1) + ((t + b ^ 3) ^ (2 ^ 5)) * ((t + b ^ 3) ^ (2 ^ 3)) * ((t + b ^ 3) ^ (2 ^ 1)) * (t + b ^ 3) := hsplit (t + b ^ 3)
      _ = ((t + 1) + 1) * ((t + b ^ 2 + b) + 1) * ((t) + 1) * ((t + b ^ 3) + 1) + (t + 1) * (t + b ^ 2 + b) * (t) * (t + b ^ 3) := by rw [show (2 : ℕ) ^ 5 = 32 by decide, show (2 : ℕ) ^ 3 = 8 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s5, s3, s1]
      _ = _ := by linear_combination (2 * t ^ 2 + 2 * b ^ 3 * t + 2 * b ^ 2 * t + 2 * b * t + 4 * t + 2 * b ^ 5 + 2 * b ^ 4 + 3 * b ^ 3 + 3 * b ^ 2 + 5 * b + 5) * ht + (2 * b * t + 2 * t + 2 * b ^ 2 + 2 * b + 1) * hb + (b ^ 2 + 2 * b) * hchar
  · apply hneq (c := b ^ 3 + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 - b ^ 2 - b - 1) * ht + (-1) * hb
  · apply hneq (c := b ^ 2)
    linear_combination (-b ^ 2) * ht + (-2 * b * t + 2 * t - b ^ 4 + b ^ 3 - b + 1) * hb + (-t - b ^ 3 - 1) * hchar
  · apply hneq (c := b + 1)
    linear_combination (-2 * t - b ^ 3 + b - 1) * hb + (b ^ 2 * t + b * t + t) * hchar

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_307 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^307+x^307=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 16)^1=V 16 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 16 16 16 256 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_4 := phi13_pow_step ι ζ hζ 16 256 256 8 2 2 p0_2 p0_2 (by decide +kernel)
  have p0_8 := phi13_pow_step ι ζ hζ 16 8 8 64 4 4 p0_4 p0_4 (by decide +kernel)
  have p0_9 := phi13_pow_step ι ζ hζ 16 64 16 1024 8 1 p0_8 p0_1 (by decide +kernel)
  have p0_18 := phi13_pow_step ι ζ hζ 16 1024 1024 128 9 9 p0_9 p0_9 (by decide +kernel)
  have p0_19 := phi13_pow_step ι ζ hζ 16 128 16 2048 18 1 p0_18 p0_1 (by decide +kernel)
  have p0_38 := phi13_pow_step ι ζ hζ 16 2048 2048 512 19 19 p0_19 p0_19 (by decide +kernel)
  have p0_76 := phi13_pow_step ι ζ hζ 16 512 512 32 38 38 p0_38 p0_38 (by decide +kernel)
  have p0_152 := phi13_pow_step ι ζ hζ 16 32 32 1024 76 76 p0_76 p0_76 (by decide +kernel)
  have p0_153 := phi13_pow_step ι ζ hζ 16 1024 16 2 152 1 p0_152 p0_1 (by decide +kernel)
  have p0_306 := phi13_pow_step ι ζ hζ 16 2 2 4 153 153 p0_153 p0_153 (by decide +kernel)
  have p0_307 := phi13_pow_step ι ζ hζ 16 4 16 64 306 1 p0_306 p0_1 (by decide +kernel)
  have p1_1 : (V 17)^1=V 17 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 17 17 17 257 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_4 := phi13_pow_step ι ζ hζ 17 257 257 9 2 2 p1_2 p1_2 (by decide +kernel)
  have p1_8 := phi13_pow_step ι ζ hζ 17 9 9 65 4 4 p1_4 p1_4 (by decide +kernel)
  have p1_9 := phi13_pow_step ι ζ hζ 17 65 17 1105 8 1 p1_8 p1_1 (by decide +kernel)
  have p1_18 := phi13_pow_step ι ζ hζ 17 1105 1105 3710 9 9 p1_9 p1_9 (by decide +kernel)
  have p1_19 := phi13_pow_step ι ζ hζ 17 3710 17 2457 18 1 p1_18 p1_1 (by decide +kernel)
  have p1_38 := phi13_pow_step ι ζ hζ 17 2457 2457 843 19 19 p1_19 p1_19 (by decide +kernel)
  have p1_76 := phi13_pow_step ι ζ hζ 17 843 843 3986 38 38 p1_38 p1_38 (by decide +kernel)
  have p1_152 := phi13_pow_step ι ζ hζ 17 3986 3986 942 76 76 p1_76 p1_76 (by decide +kernel)
  have p1_153 := phi13_pow_step ι ζ hζ 17 942 17 1712 152 1 p1_152 p1_1 (by decide +kernel)
  have p1_306 := phi13_pow_step ι ζ hζ 17 1712 1712 1442 153 153 p1_153 p1_153 (by decide +kernel)
  have p1_307 := phi13_pow_step ι ζ hζ 17 1442 17 127 306 1 p1_306 p1_1 (by decide +kernel)
  have p2_1 : (V 400)^1=V 400 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 400 400 400 266 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_4 := phi13_pow_step ι ζ hζ 400 266 266 76 2 2 p2_2 p2_2 (by decide +kernel)
  have p2_8 := phi13_pow_step ι ζ hζ 400 76 76 4015 4 4 p2_4 p2_4 (by decide +kernel)
  have p2_9 := phi13_pow_step ι ζ hζ 400 4015 400 564 8 1 p2_8 p2_1 (by decide +kernel)
  have p2_18 := phi13_pow_step ι ζ hζ 400 564 564 1328 9 9 p2_9 p2_9 (by decide +kernel)
  have p2_19 := phi13_pow_step ι ζ hζ 400 1328 400 1216 18 1 p2_18 p2_1 (by decide +kernel)
  have p2_38 := phi13_pow_step ι ζ hζ 400 1216 1216 3965 19 19 p2_19 p2_19 (by decide +kernel)
  have p2_76 := phi13_pow_step ι ζ hζ 400 3965 3965 2054 38 38 p2_38 p2_38 (by decide +kernel)
  have p2_152 := phi13_pow_step ι ζ hζ 400 2054 2054 532 76 76 p2_76 p2_76 (by decide +kernel)
  have p2_153 := phi13_pow_step ι ζ hζ 400 532 400 166 152 1 p2_152 p2_1 (by decide +kernel)
  have p2_306 := phi13_pow_step ι ζ hζ 400 166 166 1046 153 153 p2_153 p2_153 (by decide +kernel)
  have p2_307 := phi13_pow_step ι ζ hζ 400 1046 400 941 306 1 p2_306 p2_1 (by decide +kernel)
  have p3_1 : (V 401)^1=V 401 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 401 401 401 267 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_4 := phi13_pow_step ι ζ hζ 401 267 267 77 2 2 p3_2 p3_2 (by decide +kernel)
  have p3_8 := phi13_pow_step ι ζ hζ 401 77 77 4014 4 4 p3_4 p3_4 (by decide +kernel)
  have p3_9 := phi13_pow_step ι ζ hζ 401 4014 401 3082 8 1 p3_8 p3_1 (by decide +kernel)
  have p3_18 := phi13_pow_step ι ζ hζ 401 3082 3082 708 9 9 p3_9 p3_9 (by decide +kernel)
  have p3_19 := phi13_pow_step ι ζ hζ 401 708 401 2200 18 1 p3_18 p3_1 (by decide +kernel)
  have p3_38 := phi13_pow_step ι ζ hζ 401 2200 2200 834 19 19 p3_19 p3_19 (by decide +kernel)
  have p3_76 := phi13_pow_step ι ζ hζ 401 834 834 4051 38 38 p3_38 p3_38 (by decide +kernel)
  have p3_152 := phi13_pow_step ι ζ hζ 401 4051 4051 3152 76 76 p3_76 p3_76 (by decide +kernel)
  have p3_153 := phi13_pow_step ι ζ hζ 401 3152 401 3834 152 1 p3_152 p3_1 (by decide +kernel)
  have p3_306 := phi13_pow_step ι ζ hζ 401 3834 3834 2073 153 153 p3_153 p3_153 (by decide +kernel)
  have p3_307 := phi13_pow_step ι ζ hζ 401 2073 401 914 306 1 p3_306 p3_1 (by decide +kernel)
  have p4_1 : (V 3462)^1=V 3462 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 3462 3462 3462 670 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_4 := phi13_pow_step ι ζ hζ 3462 670 670 374 2 2 p4_2 p4_2 (by decide +kernel)
  have p4_8 := phi13_pow_step ι ζ hζ 3462 374 374 2787 4 4 p4_4 p4_4 (by decide +kernel)
  have p4_9 := phi13_pow_step ι ζ hζ 3462 2787 3462 1196 8 1 p4_8 p4_1 (by decide +kernel)
  have p4_18 := phi13_pow_step ι ζ hζ 3462 1196 1196 1234 9 9 p4_9 p4_9 (by decide +kernel)
  have p4_19 := phi13_pow_step ι ζ hζ 3462 1234 3462 1928 18 1 p4_18 p4_1 (by decide +kernel)
  have p4_38 := phi13_pow_step ι ζ hζ 3462 1928 1928 234 19 19 p4_19 p4_19 (by decide +kernel)
  have p4_76 := phi13_pow_step ι ζ hζ 3462 234 234 3001 38 38 p4_38 p4_38 (by decide +kernel)
  have p4_152 := phi13_pow_step ι ζ hζ 3462 3001 3001 1899 76 76 p4_76 p4_76 (by decide +kernel)
  have p4_153 := phi13_pow_step ι ζ hζ 3462 1899 3462 1812 152 1 p4_152 p4_1 (by decide +kernel)
  have p4_306 := phi13_pow_step ι ζ hζ 3462 1812 1812 440 153 153 p4_153 p4_153 (by decide +kernel)
  have p4_307 := phi13_pow_step ι ζ hζ 3462 440 3462 450 306 1 p4_306 p4_1 (by decide +kernel)
  have p5_1 : (V 3463)^1=V 3463 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 3463 3463 3463 671 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_4 := phi13_pow_step ι ζ hζ 3463 671 671 375 2 2 p5_2 p5_2 (by decide +kernel)
  have p5_8 := phi13_pow_step ι ζ hζ 3463 375 375 2786 4 4 p5_4 p5_4 (by decide +kernel)
  have p5_9 := phi13_pow_step ι ζ hζ 3463 2786 3463 968 8 1 p5_8 p5_1 (by decide +kernel)
  have p5_18 := phi13_pow_step ι ζ hζ 3463 968 968 3989 9 9 p5_9 p5_9 (by decide +kernel)
  have p5_19 := phi13_pow_step ι ζ hζ 3463 3989 3463 3903 18 1 p5_18 p5_1 (by decide +kernel)
  have p5_38 := phi13_pow_step ι ζ hζ 3463 3903 3903 2045 19 19 p5_19 p5_19 (by decide +kernel)
  have p5_76 := phi13_pow_step ι ζ hζ 3463 2045 2045 2564 38 38 p5_38 p5_38 (by decide +kernel)
  have p5_152 := phi13_pow_step ι ζ hζ 3463 2564 2564 560 76 76 p5_76 p5_76 (by decide +kernel)
  have p5_153 := phi13_pow_step ι ζ hζ 3463 560 3463 1603 152 1 p5_152 p5_1 (by decide +kernel)
  have p5_306 := phi13_pow_step ι ζ hζ 3463 1603 1603 3930 153 153 p5_153 p5_153 (by decide +kernel)
  have p5_307 := phi13_pow_step ι ζ hζ 3463 3930 3463 509 306 1 p5_306 p5_1 (by decide +kernel)
  have a0 : V 16+1=V 17 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 16 1 17 (by decide +kernel)
  have d0 : (V 16+1)^307+(V 16)^307=V 63 := by
    rw [a0]
    change (phi13WordVal ι ζ 17)^307+(phi13WordVal ι ζ 16)^307=phi13WordVal ι ζ 63
    rw [p1_307,p0_307]
    exact phi13_add_words ι ζ 127 64 63 (by decide +kernel)
  have d1 : (V 17+1)^307+(V 17)^307=V 63 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 400+1=V 401 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 400 1 401 (by decide +kernel)
  have d2 : (V 400+1)^307+(V 400)^307=V 63 := by
    rw [a2]
    change (phi13WordVal ι ζ 401)^307+(phi13WordVal ι ζ 400)^307=phi13WordVal ι ζ 63
    rw [p3_307,p2_307]
    exact phi13_add_words ι ζ 914 941 63 (by decide +kernel)
  have d3 : (V 401+1)^307+(V 401)^307=V 63 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 3462+1=V 3463 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3462 1 3463 (by decide +kernel)
  have d4 : (V 3462+1)^307+(V 3462)^307=V 63 := by
    rw [a4]
    change (phi13WordVal ι ζ 3463)^307+(phi13WordVal ι ζ 3462)^307=phi13WordVal ι ζ 63
    rw [p5_307,p4_307]
    exact phi13_add_words ι ζ 509 450 63 (by decide +kernel)
  have d5 : (V 3463+1)^307+(V 3463)^307=V 63 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 16,V 17,V 400,V 401,V 3462,V 3463]
  have hmem (i : Fin 6) : (f i+1)^307+(f i)^307=V 63 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 17 16 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 400 16 384 2709 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 400 17 385 3363 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 401 16 385 3363 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 401 17 384 2709 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 401 400 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 3462 16 3478 3446 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 3462 17 3479 860 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 3462 400 3094 3384 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 3462 401 3095 3487 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 3463 16 3479 860 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 3463 17 3478 3446 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 3463 400 3095 3487 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 3463 401 3094 3384 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 3463 3462 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 63,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_209 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^209+x^209=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 260)^1=V 260 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 260 260 260 24 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 260 24 260 1951 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 260 1951 1951 511 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_12 := phi13_pow_step ι ζ hζ 260 511 511 2720 6 6 p0_6 p0_6 (by decide +kernel)
  have p0_13 := phi13_pow_step ι ζ hζ 260 2720 260 2772 12 1 p0_12 p0_1 (by decide +kernel)
  have p0_26 := phi13_pow_step ι ζ hζ 260 2772 2772 3277 13 13 p0_13 p0_13 (by decide +kernel)
  have p0_52 := phi13_pow_step ι ζ hζ 260 3277 3277 3372 26 26 p0_26 p0_26 (by decide +kernel)
  have p0_104 := phi13_pow_step ι ζ hζ 260 3372 3372 1752 52 52 p0_52 p0_52 (by decide +kernel)
  have p0_208 := phi13_pow_step ι ζ hζ 260 1752 1752 3613 104 104 p0_104 p0_104 (by decide +kernel)
  have p0_209 := phi13_pow_step ι ζ hζ 260 3613 260 1285 208 1 p0_208 p0_1 (by decide +kernel)
  have p1_1 : (V 261)^1=V 261 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 261 261 261 25 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 261 25 261 1666 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 261 1666 1666 166 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_12 := phi13_pow_step ι ζ hζ 261 166 166 1046 6 6 p1_6 p1_6 (by decide +kernel)
  have p1_13 := phi13_pow_step ι ζ hζ 261 1046 261 622 12 1 p1_12 p1_1 (by decide +kernel)
  have p1_26 := phi13_pow_step ι ζ hζ 261 622 622 2955 13 13 p1_13 p1_13 (by decide +kernel)
  have p1_52 := phi13_pow_step ι ζ hζ 261 2955 2955 623 26 26 p1_26 p1_26 (by decide +kernel)
  have p1_104 := phi13_pow_step ι ζ hζ 261 623 623 2954 52 52 p1_52 p1_52 (by decide +kernel)
  have p1_208 := phi13_pow_step ι ζ hζ 261 2954 2954 622 104 104 p1_104 p1_104 (by decide +kernel)
  have p1_209 := phi13_pow_step ι ζ hζ 261 622 261 1477 208 1 p1_208 p1_1 (by decide +kernel)
  have p2_1 : (V 2080)^1=V 2080 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 2080 2080 2080 1536 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 2080 1536 2080 390 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 2080 390 390 30 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_12 := phi13_pow_step ι ζ hζ 2080 30 30 340 6 6 p2_6 p2_6 (by decide +kernel)
  have p2_13 := phi13_pow_step ι ζ hζ 2080 340 2080 2772 12 1 p2_12 p2_1 (by decide +kernel)
  have p2_26 := phi13_pow_step ι ζ hζ 2080 2772 2772 3277 13 13 p2_13 p2_13 (by decide +kernel)
  have p2_52 := phi13_pow_step ι ζ hζ 2080 3277 3277 3372 26 26 p2_26 p2_26 (by decide +kernel)
  have p2_104 := phi13_pow_step ι ζ hζ 2080 3372 3372 1752 52 52 p2_52 p2_52 (by decide +kernel)
  have p2_208 := phi13_pow_step ι ζ hζ 2080 1752 1752 3613 104 104 p2_104 p2_104 (by decide +kernel)
  have p2_209 := phi13_pow_step ι ζ hζ 2080 3613 2080 2089 208 1 p2_208 p2_1 (by decide +kernel)
  have p3_1 : (V 2081)^1=V 2081 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 2081 2081 2081 1537 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 2081 1537 2081 4007 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 2081 4007 4007 1727 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_12 := phi13_pow_step ι ζ hζ 2081 1727 1727 1527 6 6 p3_6 p3_6 (by decide +kernel)
  have p3_13 := phi13_pow_step ι ζ hζ 2081 1527 2081 623 12 1 p3_12 p3_1 (by decide +kernel)
  have p3_26 := phi13_pow_step ι ζ hζ 2081 623 623 2954 13 13 p3_13 p3_13 (by decide +kernel)
  have p3_52 := phi13_pow_step ι ζ hζ 2081 2954 2954 622 26 26 p3_26 p3_26 (by decide +kernel)
  have p3_104 := phi13_pow_step ι ζ hζ 2081 622 622 2955 52 52 p3_52 p3_52 (by decide +kernel)
  have p3_208 := phi13_pow_step ι ζ hζ 2081 2955 2955 623 104 104 p3_104 p3_104 (by decide +kernel)
  have p3_209 := phi13_pow_step ι ζ hζ 2081 623 2081 2281 208 1 p3_208 p3_1 (by decide +kernel)
  have p4_1 : (V 3250)^1=V 3250 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 3250 3250 3250 1926 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 3250 1926 3250 3495 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 3250 3495 3495 1695 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_12 := phi13_pow_step ι ζ hζ 3250 1695 1695 503 6 6 p4_6 p4_6 (by decide +kernel)
  have p4_13 := phi13_pow_step ι ζ hζ 3250 503 3250 580 12 1 p4_12 p4_1 (by decide +kernel)
  have p4_26 := phi13_pow_step ι ζ hζ 3250 580 580 4047 13 13 p4_13 p4_13 (by decide +kernel)
  have p4_52 := phi13_pow_step ι ζ hζ 3250 4047 4047 3328 26 26 p4_26 p4_26 (by decide +kernel)
  have p4_104 := phi13_pow_step ι ζ hζ 3250 3328 3328 648 52 52 p4_52 p4_52 (by decide +kernel)
  have p4_208 := phi13_pow_step ι ζ hζ 3250 648 648 98 104 104 p4_104 p4_104 (by decide +kernel)
  have p4_209 := phi13_pow_step ι ζ hζ 3250 98 3250 945 208 1 p4_208 p4_1 (by decide +kernel)
  have p5_1 : (V 3251)^1=V 3251 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 3251 3251 3251 1927 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 3251 1927 3251 1682 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 3251 1682 1682 422 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_12 := phi13_pow_step ι ζ hζ 3251 422 422 1054 6 6 p5_6 p5_6 (by decide +kernel)
  have p5_13 := phi13_pow_step ι ζ hζ 3251 1054 3251 2192 12 1 p5_12 p5_1 (by decide +kernel)
  have p5_26 := phi13_pow_step ι ζ hζ 3251 2192 2192 770 13 13 p5_13 p5_13 (by decide +kernel)
  have p5_52 := phi13_pow_step ι ζ hζ 3251 770 770 44 26 26 p5_26 p5_26 (by decide +kernel)
  have p5_104 := phi13_pow_step ι ζ hζ 3251 44 44 1104 52 52 p5_52 p5_52 (by decide +kernel)
  have p5_208 := phi13_pow_step ι ζ hζ 3251 1104 1104 3711 104 104 p5_104 p5_104 (by decide +kernel)
  have p5_209 := phi13_pow_step ι ζ hζ 3251 3711 3251 881 208 1 p5_208 p5_1 (by decide +kernel)
  have a0 : V 260+1=V 261 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 260 1 261 (by decide +kernel)
  have d0 : (V 260+1)^209+(V 260)^209=V 192 := by
    rw [a0]
    change (phi13WordVal ι ζ 261)^209+(phi13WordVal ι ζ 260)^209=phi13WordVal ι ζ 192
    rw [p1_209,p0_209]
    exact phi13_add_words ι ζ 1477 1285 192 (by decide +kernel)
  have d1 : (V 261+1)^209+(V 261)^209=V 192 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 2080+1=V 2081 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 2080 1 2081 (by decide +kernel)
  have d2 : (V 2080+1)^209+(V 2080)^209=V 192 := by
    rw [a2]
    change (phi13WordVal ι ζ 2081)^209+(phi13WordVal ι ζ 2080)^209=phi13WordVal ι ζ 192
    rw [p3_209,p2_209]
    exact phi13_add_words ι ζ 2281 2089 192 (by decide +kernel)
  have d3 : (V 2081+1)^209+(V 2081)^209=V 192 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 3250+1=V 3251 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3250 1 3251 (by decide +kernel)
  have d4 : (V 3250+1)^209+(V 3250)^209=V 192 := by
    rw [a4]
    change (phi13WordVal ι ζ 3251)^209+(phi13WordVal ι ζ 3250)^209=phi13WordVal ι ζ 192
    rw [p5_209,p4_209]
    exact phi13_add_words ι ζ 881 945 192 (by decide +kernel)
  have d5 : (V 3251+1)^209+(V 3251)^209=V 192 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 260,V 261,V 2080,V 2081,V 3250,V 3251]
  have hmem (i : Fin 6) : (f i+1)^209+(f i)^209=V 192 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 261 260 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 2080 260 2340 4092 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 2080 261 2341 3277 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 2081 260 2341 3277 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 2081 261 2340 4092 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 2081 2080 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 3250 260 3510 2728 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 3250 261 3511 2046 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 3250 2080 1170 7 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 3250 2081 1171 1364 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 3251 260 3511 2046 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 3251 261 3510 2728 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 3251 2080 1171 1364 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 3251 2081 1170 7 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 3251 3250 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 192,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_89 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^89+x^89=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 3834)^1=V 3834 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 3834 3834 3834 2073 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_4 := phi13_pow_step ι ζ hζ 3834 2073 2073 833 2 2 p0_2 p0_2 (by decide +kernel)
  have p0_5 := phi13_pow_step ι ζ hζ 3834 833 3834 256 4 1 p0_4 p0_1 (by decide +kernel)
  have p0_10 := phi13_pow_step ι ζ hζ 3834 256 256 8 5 5 p0_5 p0_5 (by decide +kernel)
  have p0_11 := phi13_pow_step ι ζ hζ 3834 8 3834 2092 10 1 p0_10 p0_1 (by decide +kernel)
  have p0_22 := phi13_pow_step ι ζ hζ 3834 2092 2092 1616 11 11 p0_11 p0_11 (by decide +kernel)
  have p0_44 := phi13_pow_step ι ζ hζ 3834 1616 1616 3679 22 22 p0_22 p0_22 (by decide +kernel)
  have p0_88 := phi13_pow_step ι ζ hζ 3834 3679 3679 3082 44 44 p0_44 p0_44 (by decide +kernel)
  have p0_89 := phi13_pow_step ι ζ hζ 3834 3082 3834 4025 88 1 p0_88 p0_1 (by decide +kernel)
  have p1_1 : (V 3835)^1=V 3835 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 3835 3835 3835 2072 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_4 := phi13_pow_step ι ζ hζ 3835 2072 2072 832 2 2 p1_2 p1_2 (by decide +kernel)
  have p1_5 := phi13_pow_step ι ζ hζ 3835 832 3835 3258 4 1 p1_4 p1_1 (by decide +kernel)
  have p1_10 := phi13_pow_step ι ζ hζ 3835 3258 3258 1990 5 5 p1_5 p1_5 (by decide +kernel)
  have p1_11 := phi13_pow_step ι ζ hζ 3835 1990 3835 1338 10 1 p1_10 p1_1 (by decide +kernel)
  have p1_22 := phi13_pow_step ι ζ hζ 3835 1338 1338 1484 11 11 p1_11 p1_11 (by decide +kernel)
  have p1_44 := phi13_pow_step ι ζ hζ 3835 1484 1484 3877 22 22 p1_22 p1_22 (by decide +kernel)
  have p1_88 := phi13_pow_step ι ζ hζ 3835 3877 3877 1721 44 44 p1_44 p1_44 (by decide +kernel)
  have p1_89 := phi13_pow_step ι ζ hζ 3835 1721 3835 3954 88 1 p1_88 p1_1 (by decide +kernel)
  have p2_1 : (V 4084)^1=V 4084 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 4084 4084 4084 2117 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_4 := phi13_pow_step ι ζ hζ 4084 2117 2117 3566 2 2 p2_2 p2_2 (by decide +kernel)
  have p2_5 := phi13_pow_step ι ζ hζ 4084 3566 4084 73 4 1 p2_4 p2_1 (by decide +kernel)
  have p2_10 := phi13_pow_step ι ζ hζ 4084 73 73 4030 5 5 p2_5 p2_5 (by decide +kernel)
  have p2_11 := phi13_pow_step ι ζ hζ 4084 4030 4084 2798 10 1 p2_10 p2_1 (by decide +kernel)
  have p2_22 := phi13_pow_step ι ζ hζ 4084 2798 2798 2441 11 11 p2_11 p2_11 (by decide +kernel)
  have p2_44 := phi13_pow_step ι ζ hζ 4084 2441 2441 587 22 22 p2_22 p2_22 (by decide +kernel)
  have p2_88 := phi13_pow_step ι ζ hζ 4084 587 587 3994 44 44 p2_44 p2_44 (by decide +kernel)
  have p2_89 := phi13_pow_step ι ζ hζ 4084 3994 4084 2992 88 1 p2_88 p2_1 (by decide +kernel)
  have p3_1 : (V 4085)^1=V 4085 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 4085 4085 4085 2116 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_4 := phi13_pow_step ι ζ hζ 4085 2116 2116 3567 2 2 p3_2 p3_2 (by decide +kernel)
  have p3_5 := phi13_pow_step ι ζ hζ 4085 3567 4085 594 4 1 p3_4 p3_1 (by decide +kernel)
  have p3_10 := phi13_pow_step ι ζ hζ 4085 594 594 3803 5 5 p3_5 p3_5 (by decide +kernel)
  have p3_11 := phi13_pow_step ι ζ hζ 4085 3803 4085 1023 10 1 p3_10 p3_1 (by decide +kernel)
  have p3_22 := phi13_pow_step ι ζ hζ 4085 1023 1023 2688 11 11 p3_11 p3_11 (by decide +kernel)
  have p3_44 := phi13_pow_step ι ζ hζ 4085 2688 2688 546 22 22 p3_22 p3_22 (by decide +kernel)
  have p3_88 := phi13_pow_step ι ζ hζ 4085 546 546 1060 44 44 p3_44 p3_44 (by decide +kernel)
  have p3_89 := phi13_pow_step ι ζ hζ 4085 1060 4085 2939 88 1 p3_88 p3_1 (by decide +kernel)
  have p4_1 : (V 3866)^1=V 3866 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 3866 3866 3866 1004 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_4 := phi13_pow_step ι ζ hζ 3866 1004 1004 2949 2 2 p4_2 p4_2 (by decide +kernel)
  have p4_5 := phi13_pow_step ι ζ hζ 3866 2949 3866 768 4 1 p4_4 p4_1 (by decide +kernel)
  have p4_10 := phi13_pow_step ι ζ hζ 3866 768 768 40 5 5 p4_5 p4_5 (by decide +kernel)
  have p4_11 := phi13_pow_step ι ζ hζ 3866 40 3866 1123 10 1 p4_10 p4_1 (by decide +kernel)
  have p4_22 := phi13_pow_step ι ζ hζ 3866 1123 1123 2938 11 11 p4_11 p4_11 (by decide +kernel)
  have p4_44 := phi13_pow_step ι ζ hζ 3866 2938 2938 2195 22 22 p4_22 p4_22 (by decide +kernel)
  have p4_88 := phi13_pow_step ι ζ hζ 3866 2195 2195 775 44 44 p4_44 p4_44 (by decide +kernel)
  have p4_89 := phi13_pow_step ι ζ hζ 3866 775 3866 974 88 1 p4_88 p4_1 (by decide +kernel)
  have p5_1 : (V 3867)^1=V 3867 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 3867 3867 3867 1005 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_4 := phi13_pow_step ι ζ hζ 3867 1005 1005 2948 2 2 p5_2 p5_2 (by decide +kernel)
  have p5_5 := phi13_pow_step ι ζ hζ 3867 2948 3867 1950 4 1 p5_4 p5_1 (by decide +kernel)
  have p5_10 := phi13_pow_step ι ζ hζ 3867 1950 1950 510 5 5 p5_5 p5_5 (by decide +kernel)
  have p5_11 := phi13_pow_step ι ζ hζ 3867 510 3867 1981 10 1 p5_10 p5_1 (by decide +kernel)
  have p5_22 := phi13_pow_step ι ζ hζ 3867 1981 1981 1531 11 11 p5_11 p5_11 (by decide +kernel)
  have p5_44 := phi13_pow_step ι ζ hζ 3867 1531 1531 2608 22 22 p5_22 p5_22 (by decide +kernel)
  have p5_88 := phi13_pow_step ι ζ hζ 3867 2608 2608 1824 44 44 p5_44 p5_44 (by decide +kernel)
  have p5_89 := phi13_pow_step ι ζ hζ 3867 1824 3867 773 88 1 p5_88 p5_1 (by decide +kernel)
  have a0 : V 3834+1=V 3835 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3834 1 3835 (by decide +kernel)
  have d0 : (V 3834+1)^89+(V 3834)^89=V 203 := by
    rw [a0]
    change (phi13WordVal ι ζ 3835)^89+(phi13WordVal ι ζ 3834)^89=phi13WordVal ι ζ 203
    rw [p1_89,p0_89]
    exact phi13_add_words ι ζ 3954 4025 203 (by decide +kernel)
  have d1 : (V 3835+1)^89+(V 3835)^89=V 203 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 4084+1=V 4085 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 4084 1 4085 (by decide +kernel)
  have d2 : (V 4084+1)^89+(V 4084)^89=V 203 := by
    rw [a2]
    change (phi13WordVal ι ζ 4085)^89+(phi13WordVal ι ζ 4084)^89=phi13WordVal ι ζ 203
    rw [p3_89,p2_89]
    exact phi13_add_words ι ζ 2939 2992 203 (by decide +kernel)
  have d3 : (V 4085+1)^89+(V 4085)^89=V 203 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 3866+1=V 3867 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3866 1 3867 (by decide +kernel)
  have d4 : (V 3866+1)^89+(V 3866)^89=V 203 := by
    rw [a4]
    change (phi13WordVal ι ζ 3867)^89+(phi13WordVal ι ζ 3866)^89=phi13WordVal ι ζ 203
    rw [p5_89,p4_89]
    exact phi13_add_words ι ζ 773 974 203 (by decide +kernel)
  have d5 : (V 3867+1)^89+(V 3867)^89=V 203 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 3834,V 3835,V 4084,V 4085,V 3866,V 3867]
  have hmem (i : Fin 6) : (f i+1)^89+(f i)^89=V 203 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 3835 3834 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 4084 3834 270 2673 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 4084 3835 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 4085 3834 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 4085 3835 270 2673 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 4085 4084 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 3866 3834 480 529 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 3866 3835 481 1752 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 3866 4084 238 2700 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 3866 4085 239 2605 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 3867 3834 481 1752 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 3867 3835 480 529 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 3867 4084 239 2605 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 3867 4085 238 2700 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 3867 3866 1 1 (by decide +kernel) (by decide +kernel)
  have hinj : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact False.elim (ne1_0 e)
      | exact False.elim (ne1_0 e.symm)
      | exact False.elim (ne2_0 e)
      | exact False.elim (ne2_0 e.symm)
      | exact False.elim (ne2_1 e)
      | exact False.elim (ne2_1 e.symm)
      | exact False.elim (ne3_0 e)
      | exact False.elim (ne3_0 e.symm)
      | exact False.elim (ne3_1 e)
      | exact False.elim (ne3_1 e.symm)
      | exact False.elim (ne3_2 e)
      | exact False.elim (ne3_2 e.symm)
      | exact False.elim (ne4_0 e)
      | exact False.elim (ne4_0 e.symm)
      | exact False.elim (ne4_1 e)
      | exact False.elim (ne4_1 e.symm)
      | exact False.elim (ne4_2 e)
      | exact False.elim (ne4_2 e.symm)
      | exact False.elim (ne4_3 e)
      | exact False.elim (ne4_3 e.symm)
      | exact False.elim (ne5_0 e)
      | exact False.elim (ne5_0 e.symm)
      | exact False.elim (ne5_1 e)
      | exact False.elim (ne5_1 e.symm)
      | exact False.elim (ne5_2 e)
      | exact False.elim (ne5_2 e.symm)
      | exact False.elim (ne5_3 e)
      | exact False.elim (ne5_3 e.symm)
      | exact False.elim (ne5_4 e)
      | exact False.elim (ne5_4 e.symm)
  exact ⟨V 203,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

section

open OMA.S_oeis_a401119

theorem differenceFiber_map_le {K L : Type*} [Field K] [Field L] [Finite L]
    (f : K →+* L) (d : ℕ) (a b : K) :
    (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard := by
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    change (f x + f a) ^ d + f x ^ d = f b
    have h : (x + a) ^ d + x ^ d = b := hx
    simpa only [map_add, map_pow] using congrArg f h
  · exact f.injective.injOn

theorem galoisField_subfield_embeds {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) :
    Nonempty (GaloisField 2 t →ₐ[ZMod 2] GaloisField 2 n) := by
  apply FiniteField.nonempty_algHom_of_finrank_dvd
  rw [GaloisField.finrank 2 ht, GaloisField.finrank 2 hn]
  exact hdiv

theorem diffUnif_subfield_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) :
    diffUnif t d ≤ diffUnif n d := by
  obtain ⟨f⟩ := galoisField_subfield_embeds ht hn hdiv
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 t) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    calc
      (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard :=
        differenceFiber_map_le f.toRingHom d a b
      _ ≤ diffUnif n d :=
        ncard_differenceFiber_le_diffUnif n d (f a) (f b) ((map_ne_zero f).mpr ha)

theorem diffUnif_subfield_mod_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) ≠ 0) :
    diffUnif t (d % (2 ^ t - 1)) ≤ diffUnif n d := by
  rw [← diffUnif_mod t d ht hd hr]
  exact diffUnif_subfield_le ht hn hdiv d

theorem diffUnif_linear (t : ℕ) (ht : t ≠ 0) :
    diffUnif t 1 = 2 ^ t := by
  apply le_antisymm (diffUnif_le_pow t 1 ht)
  have hset : differenceFiber 1 (1 : GaloisField 2 t) 1 = Set.univ := by
    ext x
    change ((x + 1) ^ 1 + x ^ 1 = 1) ↔ x ∈ Set.univ
    simp only [pow_one, Set.mem_univ, iff_true]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  have h := ncard_differenceFiber_le_diffUnif t 1 (1 : GaloisField 2 t) 1 one_ne_zero
  rwa [hset, Set.ncard_univ, GaloisField.card 2 t ht] at h

end

section

open OMA.S_oeis_a401119

theorem diffUnif_frobenius_exponent (t j : ℕ) (ht : t ≠ 0) :
    diffUnif t (2 ^ j) = 2 ^ t := by
  have h := diffUnif_frobenius t 1 j
  simpa only [Nat.mul_one, diffUnif_linear t ht] using h

theorem frobenius_subfield_obstruction {t n d j : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hr : d % (2 ^ t - 1) = 2 ^ j) :
    2 ^ t ≤ diffUnif n d := by
  have hp : 2 ^ j ≠ 0 := pow_ne_zero j (by decide)
  have h := diffUnif_subfield_mod_le ht hn hdiv d hd (hr.symm ▸ hp)
  rwa [hr, diffUnif_frobenius_exponent t j ht] at h

theorem four_le_diffUnif_of_coprime_even {n d : ℕ} (hn : 0 < n)
    (heven : Even n) (hd : d ≠ 0) (hcop : Nat.gcd d (2 ^ n - 1) = 1) :
    4 ≤ diffUnif n d := by
  have htwo : 2 ∣ n := even_iff_two_dvd.mp heven
  have hthree : 3 ∣ 2 ^ n - 1 := by
    have h := Nat.pow_sub_one_mod_pow_sub_one 2 2 n
    have hmod := Nat.even_iff.mp heven
    norm_num [hmod] at h
    exact Nat.dvd_of_mod_eq_zero h
  have hnot : ¬ 3 ∣ d := by
    intro h
    have hh := Nat.dvd_gcd h hthree
    rw [hcop] at hh
    norm_num at hh
  have hrem : d % 3 = 1 ∨ d % 3 = 2 := by
    have hlt := Nat.mod_lt d (by decide : 0 < 3)
    have hne : d % 3 ≠ 0 := fun hz => hnot (Nat.dvd_of_mod_eq_zero hz)
    omega
  rcases hrem with h | h
  · exact frobenius_subfield_obstruction (t := 2) (j := 0)
      (by decide) (by omega) htwo hd h
  · exact frobenius_subfield_obstruction (t := 2) (j := 1)
      (by decide) (by omega) htwo hd h

theorem diffUnif_four_iff_le_four_of_coprime_even {n d : ℕ} (hn : 0 < n)
    (heven : Even n) (hd : d ≠ 0) (hcop : Nat.gcd d (2 ^ n - 1) = 1) :
    diffUnif n d = 4 ↔ diffUnif n d ≤ 4 := by
  constructor
  · intro h
    exact h.le
  · intro h
    exact le_antisymm h (four_le_diffUnif_of_coprime_even hn heven hd hcop)

end

section

open OMA.S_oeis_a401119

theorem twelve_symmetry_preserves_du {d r j : ℕ} (hd : d ≠ 0) (hr : r ≠ 0) (hj : j < 12)
    (h : d = (2^j*r)%4095 ∨ (d*r)%4095 = 2^j) : diffUnif 12 d = diffUnif 12 r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod 12 r j (by decide) hr hd
  · have hs : j + (12-j) = 12 := by omega
    have hp : (d*(2^(12-j)*r))%4095 = 1 := by
      calc
        (d*(2^(12-j)*r))%4095 = ((d*r)*2^(12-j))%4095 := by ac_rfl
        _ = (((d*r)%4095)*2^(12-j))%4095 := (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h, ←pow_add, hs]; decide
    exact (diffUnif_eq_of_mod_inverse 12 d (2^(12-j)*r) (by decide) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hr) hp).trans
        (diffUnif_frobenius 12 r (12-j))

theorem twelve_unit_orbit_of_residual_exclusions
    (hex : ∀ r ∈ twelveClassReps, 4 < diffUnif 12 r) {d : ℕ}
    (hd : d ∈ Finset.Icc 1 4094) (hu : d.gcd 4095=1) (hf : diffUnif 12 d=4) :
    orbit 12 d ∈ twelvePositiveOrbits := by
  have hh := Finset.mem_Icc.mp hd
  have hd0 : d ≠ 0 := by omega
  obtain h | h | h | h | h := twelve_reduced_unit_cover d (by omega) hu
  · obtain ⟨j,_,hj⟩ := h
    have hb := frobenius_subfield_obstruction (t:=3) (n:=12) (d:=d) (j:=j)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · obtain ⟨j,_,hj⟩ := h
    have hb := frobenius_subfield_obstruction (t:=4) (n:=12) (d:=d) (j:=j)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · obtain ⟨j,_,hj⟩ := h
    have hb := frobenius_subfield_obstruction (t:=6) (n:=12) (d:=d) (j:=j)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · exact h
  · obtain ⟨r,hr,j,hj,he⟩ := h
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact (by decide : 0 ∉ twelveClassReps) hr
    have hb := hex r hr
    rw [← twelve_symmetry_preserves_du hd0 hr0 hj he,hf] at hb
    omega

end

section

open Classical

open OMA.S_oeis_a401119
open scoped BigOperators

/- Integration of the inverse-exponent baseline for the exact oeis-a401119
definition attributed to @max-otc. No classification assertion is used here. -/

theorem inverse_exponent_mem_Icc {n : ℕ} (hn : 2 ≤ n) :
    2 ^ n - 2 ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩

theorem inverse_exponent_admissible {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    2 ^ n - 2 ∈ (Finset.Icc 1 (2 ^ n - 2)).filter
      (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4) := by
  classical
  exact Finset.mem_filter.mpr
    ⟨inverse_exponent_mem_Icc hn, inverse_exponent_gcd hn, diffUnif_inverse hn heven⟩

theorem inverse_orbit_mem {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    orbit n (2 ^ n - 2) ∈
      ((Finset.Icc 1 (2 ^ n - 2)).filter
        (fun d => Nat.gcd d (2 ^ n - 1) = 1 ∧ diffUnif n d = 4)).image (orbit n) := by
  classical
  exact Finset.mem_image.mpr
    ⟨2 ^ n - 2, inverse_exponent_admissible hn heven, rfl⟩

theorem one_le_a {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    1 ≤ a n := by
  classical
  unfold a
  exact Finset.card_pos.mpr ⟨orbit n (2 ^ n - 2), inverse_orbit_mem hn heven⟩

end

section

open OMA.S_oeis_a401119
open Classical

theorem subfield_mersenne_dvd {t n : ℕ} (h : t ∣ n) : 2^t-1 ∣ 2^n-1 := by
  apply Nat.gcd_eq_left_iff_dvd.mp
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_left_iff_dvd.mpr h]

theorem subfield_unit_residue {t n d : ℕ} (ht : 2 ≤ t) (hdiv : t ∣ n)
    (hc : Nat.gcd d (2^n-1)=1) :
    d%(2^t-1) ∈ Finset.Icc 1 (2^t-2) ∧ Nat.gcd (d%(2^t-1)) (2^t-1)=1 := by
  have hu : Nat.gcd d (2^t-1) = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro a ha hb
    exact Nat.gcd_eq_one_iff.mp hc a ha (hb.trans (subfield_mersenne_dvd hdiv))
  have hr : Nat.gcd (d%(2^t-1)) (2^t-1)=1 := (Nat.mod_modEq d (2^t-1)).gcd_eq.trans hu
  have hq : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hp : d%(2^t-1) ≠ 0 := by
    intro h
    rw [h, Nat.gcd_zero_left] at hr
    omega
  have hlt := Nat.mod_lt d (by omega : 0 < 2^t-1)
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,hr⟩

theorem even_subfield_preserves_four {t n d : ℕ} (ht : 2 ≤ t) (hn : 0<n) (he : Even t)
    (hdiv : t ∣ n) (hd : d ≠ 0) (hc : Nat.gcd d (2^n-1)=1) (hdu : diffUnif n d=4) :
    diffUnif t (d%(2^t-1))=4 := by
  obtain ⟨hr,hu⟩ := subfield_unit_residue ht hdiv hc
  have hp := Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  apply (diffUnif_four_iff_le_four_of_coprime_even (by omega : 0<t) he hp hu).mpr
  exact (diffUnif_subfield_mod_le (by omega : t ≠ 0) (by omega : n ≠ 0) hdiv d hd hp).trans hdu.le

theorem even_subfield_admissible_residue {t n d : ℕ} (ht : 2 ≤ t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    d%(2^t-1) ∈ (Finset.Icc 1 (2^t-2)).filter
      (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4) := by
  obtain ⟨hI,hc,hu⟩ := Finset.mem_filter.mp hd
  obtain ⟨hr,hcop⟩ := subfield_unit_residue ht hdiv hc
  exact Finset.mem_filter.mpr ⟨hr,hcop,even_subfield_preserves_four ht hn he hdiv
    (Nat.ne_of_gt (Finset.mem_Icc.mp hI).1) hc hu⟩

theorem frobenius_orbit_restrict {n t : ℕ} (hn : 0<n) (ht : 0<t) (hdiv : t ∣ n) (d : ℕ) :
    (orbit n d).image (fun x => x%(2^t-1)) = orbit t (d%(2^t-1)) := by
  rw [orbit_mod_base]
  have hm := subfield_mersenne_dvd hdiv
  have hle := Nat.le_of_dvd hn hdiv
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨v,hv,rfl⟩
    rcases Finset.mem_image.mp hv with ⟨k,_,rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨k%t,Finset.mem_range.mpr (Nat.mod_lt _ ht),?_⟩
    rw [Nat.mod_mod_of_dvd _ hm]
    exact (power_index_remainder t d k).symm
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨k,hk,rfl⟩
    exact Finset.mem_image.mpr ⟨(2^k*d)%(2^n-1),
      Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le hle),rfl⟩,
      Nat.mod_mod_of_dvd _ hm⟩

theorem unique_subfield_forces_inverse_orbit {t n d : ℕ} (ht : 2≤t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n) (hone : a t=1)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit t (d%(2^t-1)) = orbit t (2^t-2) := by
  let S := ((Finset.Icc 1 (2^t-2)).filter
    (fun j => Nat.gcd j (2^t-1)=1 ∧ diffUnif t j=4)).image (orbit t)
  have hc : S.card=1 := hone
  have hi : orbit t (2^t-2) ∈ S := inverse_orbit_mem ht he
  have hj : orbit t (d%(2^t-1)) ∈ S := Finset.mem_image.mpr
    ⟨d%(2^t-1),even_subfield_admissible_residue ht hn he hdiv hd,rfl⟩
  by_contra hne
  have hsub : ({orbit t (d%(2^t-1)), orbit t (2^t-2)} : Finset (Finset ℕ)) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact hj
    · exact hi
  have hh := Finset.card_le_card hsub
  rw [Finset.card_pair hne,hc] at hh
  omega

theorem unique_even_subfield_normal_form {t n d : ℕ} (ht : 2≤t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n) (hone : a t=1)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e ∈ orbit n d, ∃ u : ℕ, e+1=(2^t-1)*u := by
  have him := (frobenius_orbit_restrict hn (by omega) hdiv d).trans
    (unique_subfield_forces_inverse_orbit ht hn he hdiv hone hd)
  have hq : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0<2) ht
  have hself : 2^t-2 ∈ orbit t (2^t-2) := by
    apply Finset.mem_image.mpr
    refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩
    simp only [pow_zero,one_mul,Nat.mod_eq_of_lt (by omega : 2^t-2 < 2^t-1)]
  rw [← him] at hself
  obtain ⟨e,heorb,her⟩ := Finset.mem_image.mp hself
  refine ⟨e,heorb,e/(2^t-1)+1,?_⟩
  have hsum := Nat.mod_add_div e (2^t-1)
  change e%(2^t-1)=2^t-2 at her
  rw [mul_add,mul_one]
  omega

end

end MathFleet.W23.A401119
