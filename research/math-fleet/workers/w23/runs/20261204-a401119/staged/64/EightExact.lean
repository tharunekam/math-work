import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import Mathlib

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

open OMA.S_oeis_a401119

def eightResidual (i : Fin 4) : ℕ := ![7,11,13,43] i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem eight_unit_cover : ∀ d : Fin 255, d.val.gcd 255=1 →
    (∃ j : Fin 4, d.val%15=2^j.val) ∨ orbit 8 d.val = orbit 8 254 ∨
    ∃ i : Fin 4, ∃ j : Fin 8,
      d.val=(2^j.val*eightResidual i)%255 ∨ (d.val*eightResidual i)%255=2^j.val := by
  decide +kernel

theorem eight_symmetry_preserves_du {d r j : ℕ} (hd : d≠0) (hr : r≠0) (hj : j < 8)
    (h : d=(2^j*r)%255 ∨ (d*r)%255=2^j) : diffUnif 8 d=diffUnif 8 r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod 8 r j (by decide) hr hd
  · have hs : j+(8-j)=8 := by omega
    have hp : (d*(2^(8-j)*r))%255=1 := by
      calc
        (d*(2^(8-j)*r))%255=((d*r)*2^(8-j))%255 := by ac_rfl
        _ = (((d*r)%255)*2^(8-j))%255 := (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h,←pow_add,hs]; decide
    exact (diffUnif_eq_of_mod_inverse 8 d (2^(8-j)*r) (by decide) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2:ℕ)≠0)) hr) hp).trans
        (diffUnif_frobenius 8 r (8-j))

theorem eight_orbit_of_four_witnesses (h7 : 4 < diffUnif 8 7) (h11 : 4 < diffUnif 8 11)
    (h13 : 4 < diffUnif 8 13) (h43 : 4 < diffUnif 8 43)
    {d : ℕ} (hd : d ∈ Finset.Icc 1 254) (hu : d.gcd 255=1) (hf : diffUnif 8 d=4) :
    orbit 8 d=orbit 8 254 := by
  have hbounds := Finset.mem_Icc.mp hd
  have hlt : d<255 := by omega
  have hd0 : d≠0 := by omega
  obtain h | h | h := eight_unit_cover ⟨d,hlt⟩ hu
  · obtain ⟨j,hj⟩ := h
    have hbad := frobenius_subfield_obstruction (t:=4) (n:=8) (d:=d) (j:=j.val)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · exact h
  · obtain ⟨i,j,h⟩ := h
    have hp : ∀ k : Fin 4, eightResidual k ≠ 0 := by decide +kernel
    have cases8 : ∀ k : Fin 4, eightResidual k = 7 ∨ eightResidual k = 11 ∨
        eightResidual k = 13 ∨ eightResidual k = 43 := by decide +kernel
    have hex : 4 < diffUnif 8 (eightResidual i) := by
      rcases cases8 i with hi | hi | hi | hi
      · rw [hi]; exact h7
      · rw [hi]; exact h11
      · rw [hi]; exact h13
      · rw [hi]; exact h43
    have hs := eight_symmetry_preserves_du hd0 (hp i) j.isLt h
    rw [←hs,hf] at hex
    exact (Nat.lt_irrefl 4 hex).elim

theorem eight_upper_of_four_witnesses (h7 : 4 < diffUnif 8 7) (h11 : 4 < diffUnif 8 11)
    (h13 : 4 < diffUnif 8 13) (h43 : 4 < diffUnif 8 43) : a 8 ≤ 1 := by
  classical
  let S := ((Finset.Icc 1 (2^8-2)).filter
    (fun d => Nat.gcd d (2^8-1)=1 ∧ diffUnif 8 d=4)).image (orbit 8)
  have hs : S ⊆ {orbit 8 254} := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_singleton.mpr (eight_orbit_of_four_witnesses h7 h11 h13 h43 hr hc hf)
  change S.card ≤ 1
  simpa only [Finset.card_singleton] using Finset.card_le_card hs

end

section

open OMA.S_oeis_a401119

theorem dimension_eight_exact : a 8 = 1 := by
  apply le_antisymm _ (one_le_a (by decide) (by decide))
  exact eight_upper_of_four_witnesses
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_seven)
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_eleven)
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_thirteen)
    (lt_of_lt_of_le (by decide : 4 < 6) six_le_diffUnif_eight_fortythree)

theorem unique_inverse_projection_mod_255 {n d : ℕ} (hn : 0 < n) (hn8 : 8 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    orbit 8 (d%255) = orbit 8 254 :=
  unique_subfield_forces_inverse_orbit (by decide) hn (by decide) hn8 dimension_eight_exact hd

theorem canonical_minus_one_mod_255 {n d : ℕ} (hn : 0 < n) (hn8 : 8 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    ∃ e ∈ orbit n d, ∃ u : ℕ, e+1=255*u :=
  unique_even_subfield_normal_form (by decide) hn (by decide) hn8 dimension_eight_exact hd

end

section

open Polynomial

theorem packed_value_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : R) (w a : ℕ) : f (packedValue z w a) = packedValue (f z) w a := by
  induction w generalizing a with
  | zero => exact map_zero f
  | succ w ih =>
    change f ((if a.testBit 0 then 1 else 0)+z*packedValue z w (a/2)) =
      (if a.testBit 0 then 1 else 0) + f z * packedValue (f z) w (a/2)
    rw [map_add, map_mul, ih]
    cases h : a.testBit 0 <;> simp [h]

theorem packed_value_variable {R : Type*} [CommRing R] (z : R) {w : ℕ}
    (hw : 2≤w) : packedValue z w 2=z := by
  obtain ⟨k,hk⟩ : ∃ k, w=k+2 := ⟨w-2,by omega⟩
  rw [hk]
  change 0 + z * (1 + z * packedValue z k 0) = z
  rw [packed_value_zero]
  ring

noncomputable def packedModelPolynomial (K : Type*) [CommRing K] (w red : ℕ) : K[X] :=
  X^w - packedValue X w red

theorem packed_model_polynomial_divides {K : Type*} [Field K] [CharP K 2] {w red : ℕ}
    (hw : 2≤w) (hc : packedPow w red 2 (w+1) (2^w)=2) :
    packedModelPolynomial K w red ∣ (X^(2^w)-X : K[X]) := by
  let f := packedModelPolynomial K w red
  let z := AdjoinRoot.root f
  have h2 : (1 : AdjoinRoot f) + 1 = 0 := by
    simpa only [map_add, map_one, map_zero] using
      congrArg (AdjoinRoot.of f) (CharTwo.add_self_eq_zero (1 : K))
  have hz : z^w=packedValue z w red := by
    apply sub_eq_zero.mp
    have hm := AdjoinRoot.mk_self (f:=f)
    change AdjoinRoot.mk f (X^w-packedValue X w red)=0 at hm
    simpa only [map_sub, map_pow, packed_value_map, AdjoinRoot.mk_X] using hm
  have hd : 2^w < 2^(w+1) := by rw [pow_succ]; have := Nat.two_pow_pos w; omega
  have hp := packed_pow_sound z h2 (by omega : 0<w) red 2 (w+1) (2^w) hz hd
  rw [hc, packed_value_variable z hw] at hp
  apply (AdjoinRoot.mk_eq_zero (f := f)).mp
  simp only [map_sub, map_pow, AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr hp.symm

theorem packed_model_exists_root {n red : ℕ} (hn : 2≤n)
    (hc : packedPow n red 2 (n+1) (2^n)=2)
    (hdeg : (packedModelPolynomial (GaloisField 2 n) n red).natDegree≠0) :
    ∃ z : GaloisField 2 n, z^n=packedValue z n red := by
  let K := GaloisField 2 n
  have hs : (X^(2^n : ℕ)-X : K[X]).Splits := by
    rw [← GaloisField.card 2 n (by omega)]
    exact Polynomial.splits_X_pow_nat_card_sub_X
  have hp : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hnz : (X^(2^n : ℕ)-X : K[X])≠0 := by
    intro h
    have hh := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    simp only [natDegree_X_pow, natDegree_X] at hh
    omega
  have hf := hs.of_dvd hnz (packed_model_polynomial_divides hn hc)
  obtain ⟨z,hz⟩ := hf.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne hdeg)
  refine ⟨z,sub_eq_zero.mp ?_⟩
  have he := packed_value_map (evalRingHom z) X n red
  change eval z (packedValue X n red) = packedValue (eval z X) n red at he
  rw [eval_X] at he
  simpa only [packedModelPolynomial, eval_sub, eval_pow, eval_X, he] using hz

theorem packed_model_order_of_certificates {K : Type*} [Field K] [CharP K 2] {n red : ℕ}
    (hn : 2≤n) (z : K) (hz : z^n=packedValue z n red)
    (hfull : packedPow n red 2 n (2^n-1)=1)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ 2^n-1 → ∃ t : ℕ,
      packedMul n red ((packedPow n red 2 n ((2^n-1)/p)) ^^^ 1) t=1) :
    orderOf z=2^n-1 := by
  have h2 := CharTwo.add_self_eq_zero (1:K)
  have hpos : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hs (d : ℕ) (hd : d<2^n) : packedValue z n (packedPow n red 2 n d) = z^d := by
    simpa only [packed_value_variable z hn] using
      packed_pow_sound z h2 (by omega : 0<n) red 2 n d hz hd
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · rw [← hs (2^n-1) (by omega), hfull, packed_value_one z (by omega)]
  · intro p hp hd he
    obtain ⟨t,ht⟩ := hprime p hp hd
    have hh := packed_mul_sound z h2 n red ((packedPow n red 2 n ((2^n-1)/p)) ^^^ 1) t hz
    have hlt : (2^n-1)/p < 2^n := (Nat.div_le_self _ _).trans_lt (by omega)
    rw [ht, packed_value_one z (by omega), packed_value_xor z h2,
      hs _ hlt, packed_value_one z (by omega), he, h2, zero_mul] at hh
    exact one_ne_zero hh

theorem packed_model_bijective {n red : ℕ} (hn : 2≤n) (z : GaloisField 2 n)
    (hz : z^n=packedValue z n red) (ho : orderOf z=2^n-1) :
    Function.Bijective (fun a : Fin (2^n) => packedValue z n a.val) := by
  classical
  let K := GaloisField 2 n
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Nat.card K=2^n := GaloisField.card 2 n (by omega)
  have hpos : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hne : z≠0 := by
    intro h
    have hh := pow_orderOf_eq_one z
    rw [ho,h,zero_pow (by omega : 2^n-1≠0)] at hh
    exact zero_ne_one hh
  let u : Kˣ := Units.mk0 z hne
  have hu : orderOf u=2^n-1 := (orderOf_units (y:=u)).symm.trans ho
  let g : Fin (2^n-1) → Kˣ := fun i=>u^i.val
  have hg : Function.Injective g := by
    intro i j hij
    have hh := pow_eq_pow_iff_modEq.mp (show u^i.val=u^j.val from hij)
    rw [hu] at hh
    exact Fin.ext (hh.eq_of_lt_of_lt i.isLt j.isLt)
  have hcard : Fintype.card (Fin (2^n-1))=Fintype.card Kˣ := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_units, hc]
  have hsur := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hcard⟩).2
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro x
    by_cases hx : x=0
    · let a : Fin (2^n) := ⟨0,by omega⟩
      exact ⟨a,(packed_value_zero z n).trans hx.symm⟩
    · obtain ⟨i, hi⟩ := hsur (Units.mk0 x hx)
      have hpow : z^i.val=x := congrArg Units.val hi
      let word := packedPow n red 2 n i.val
      refine ⟨⟨word % 2^n, Nat.mod_lt _ (by omega)⟩, ?_⟩
      change packedValue z n (word % 2^n)=x
      rw [packed_value_mod]
      have hh := packed_pow_sound z (CharTwo.add_self_eq_zero (1:K)) (by omega : 0<n)
        red 2 n i.val hz (i.isLt.trans (by omega : 2^n-1 < 2^n))
      exact hh.trans (by rw [packed_value_variable z hn, hpow])
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hc]

theorem packed_value_natDegree_lt {K : Type*} [Field K] (w a : ℕ) (hw : 0<w) :
    (packedValue (X : K[X]) w a).natDegree<w := by
  induction w generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k=0
    · subst k
      cases h : a.testBit 0 <;> simp [packedValue,h]
    · have hlow := ih (a/2) (by omega)
      change ((if a.testBit 0 then (1:K[X]) else 0) + X*packedValue X k (a/2)).natDegree<k+1
      apply (natDegree_add_le _ _).trans_lt
      apply max_lt
      · cases h : a.testBit 0 <;> simp
      · have hmul := natDegree_mul_le (p:=(X : K[X])) (q:=packedValue X k (a/2))
        rw [natDegree_X] at hmul
        omega

theorem packed_model_natDegree {K : Type*} [Field K] {w : ℕ} (hw : 0<w) (red : ℕ) :
    (packedModelPolynomial K w red).natDegree=w := by
  have he := packed_value_natDegree_lt (K:=K) w red hw
  rw [packedModelPolynomial, natDegree_sub_eq_left_of_natDegree_lt (by
    rwa [natDegree_X_pow]), natDegree_X_pow]

theorem packed_model_exists_root_of_frob {n red : ℕ} (hn : 2≤n)
    (hc : packedPow n red 2 (n+1) (2^n)=2) :
    ∃ z : GaloisField 2 n, z^n=packedValue z n red := by
  exact packed_model_exists_root hn hc (by
    rw [packed_model_natDegree (by omega : 0<n)]
    omega)

end

section

open OMA.S_oeis_a401119

def packedDifference (w red k d x : ℕ) : ℕ :=
  (packedPow w red (x ^^^ 1) k d) ^^^ (packedPow w red x k d)

def packedPairInputs (xs : List ℕ) : List ℕ := xs.flatMap (fun x => [x, x ^^^ 1])

def packedCollisionCheck (w red k d b : ℕ) (xs : List ℕ) : Bool :=
  decide (d < 2^k) && (((packedPairInputs xs).toFinset.card == 6) &&
    xs.all (fun x => decide (x < 2^w) && (decide ((x ^^^ 1) < 2^w) &&
      (packedDifference w red k d x == b))))

theorem packed_difference_sound {K : Type*} [Field K] [CharP K 2]
    (z : K) {w : ℕ} (hw : 0 < w) (red k d x : ℕ)
    (hz : z^w = packedValue z w red) (hd : d < 2^k) :
    packedValue z w (packedDifference w red k d x) =
      (packedValue z w x + 1)^d + (packedValue z w x)^d := by
  have h2 := CharTwo.add_self_eq_zero (1 : K)
  rw [packedDifference, packed_value_xor z h2,
    packed_pow_sound z h2 hw red (x ^^^ 1) k d hz hd,
    packed_pow_sound z h2 hw red x k d hz hd, packed_value_xor z h2,
    packed_value_one z hw]

theorem packed_collision_six {n w red k d b : ℕ} (z : GaloisField 2 n)
    (hw : 0<w) (hz : z^w = packedValue z w red)
    (hi : Function.Injective (fun x : Fin (2^w) => packedValue z w x.val))
    (xs : List ℕ) (h : packedCollisionCheck w red k d b xs = true) :
    6 ≤ diffUnif n d := by
  classical
  simp only [packedCollisionCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨hd,hcard,hxs⟩ := h
  let W := (packedPairInputs xs).toFinset
  let f := packedValue z w
  have hrow {u : ℕ} (hu : u ∈ xs) :
      u < 2^w ∧ (u ^^^ 1) < 2^w ∧ (f u + 1)^d + (f u)^d = f b := by
    obtain ⟨ha,ht,hv⟩ := hxs u hu
    refine ⟨ha,ht,?_⟩
    exact (packed_difference_sound z hw red k d u hz hd).symm.trans (congrArg f hv)
  have hfull {x : ℕ} (hx : x ∈ W) : x < 2^w ∧ (f x+1)^d+(f x)^d=f b := by
    change x ∈ (packedPairInputs xs).toFinset at hx
    have hx' := List.mem_toFinset.mp hx
    obtain ⟨u,hu,hpair⟩ := List.mem_flatMap.mp hx'
    obtain ⟨hr,ht,hout⟩ := hrow hu
    simp only [List.mem_cons, List.mem_singleton] at hpair
    rcases hpair with rfl|rfl
    · exact ⟨hr,hout⟩
    · refine ⟨ht,?_⟩
      have hp : f (u ^^^ 1)=f u+1 := by
        rw [show f (u ^^^ 1)=f u+f 1 from packed_value_xor z (CharTwo.add_self_eq_zero _) w u 1,
          show f 1=1 from packed_value_one z hw]
      rw [hp, CharTwo.add_cancel_right, add_comm]
      exact hout
  have hinj : Set.InjOn f (W : Set ℕ) := by
    intro x hx y hy he
    let xx : Fin (2^w) := ⟨x,(hfull hx).1⟩
    let yy : Fin (2^w) := ⟨y,(hfull hy).1⟩
    exact congrArg Fin.val (hi (show packedValue z w xx.val=packedValue z w yy.val from he))
  have hsz : (W.image f).card=6 := (Finset.card_image_of_injOn hinj).trans hcard
  have hsub : (↑(W.image f) : Set (GaloisField 2 n)) ⊆ differenceFiber d 1 (f b) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (hfull hx).2
  have hlow := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset, hsz] at hlow
  exact hlow.trans (ncard_differenceFiber_le_diffUnif n d 1 (f b) one_ne_zero)

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packed16_frobenius_check : packedPow 16 45 2 17 65536 = 2 := by decide +kernel

def packed16OrderChecks : List (ℕ × ℕ) :=
  [(3,44234),(5,15375),(17,32631),(257,43632)]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packed16_order_checks :
    packedPow 16 45 2 16 65535 = 1 ∧
    packed16OrderChecks.all (fun pt =>
      packedMul 16 45 ((packedPow 16 45 2 16 (65535/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel

theorem packed16_prime_index {p : ℕ} (hp : p.Prime) (hd : p∣65535) :
    ∃ t : ℕ, (p,t) ∈ packed16OrderChecks := by
  have hm := hp.mem_primeFactors hd (by decide : (65535:ℕ)≠0)
  have hset : (65535:ℕ).primeFactors = {3,5,17,257} := by decide +kernel
  rw [hset] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact ⟨44234, by decide⟩
  · exact ⟨15375, by decide⟩
  · exact ⟨32631, by decide⟩
  · exact ⟨43632, by decide⟩

theorem packed16_model :
    ∃ z : GaloisField 2 16, z^16=packedValue z 16 45 ∧
      Function.Bijective (fun a : Fin (2^16) => packedValue z 16 a.val) := by
  obtain ⟨z,hz⟩ := packed_model_exists_root_of_frob (n := 16) (red := 45)
    (by decide) packed16_frobenius_check
  have ho := packed_model_order_of_certificates (by decide : 2≤16) z hz packed16_order_checks.1
    (fun p hp hd => by
      obtain ⟨t,ht⟩ := packed16_prime_index hp hd
      exact ⟨t,beq_iff_eq.mp (List.all_eq_true.mp packed16_order_checks.2 (p,t) ht)⟩)
  exact ⟨z,hz,packed_model_bijective (by decide) z hz ho⟩

theorem packed16_collision_six {d b : ℕ} {xs : List ℕ}
    (h : packedCollisionCheck 16 45 16 d b xs=true) : 6≤diffUnif 16 d := by
  obtain ⟨z,hz,hi⟩ := packed16_model
  exact packed_collision_six z (by decide) hz hi.1 xs h

end

section

open OMA.S_oeis_a401119
open Classical

def sixteenNormalized (u : Fin 257) : ℕ := 255*u.val+254

def sixteenBadRep (i : Fin 64) : ℕ :=
  ![253, 763, 1783, 3823, 127, 191, 223, 239, 247, 251,
    509, 637, 701, 733, 749, 757, 761, 1019, 1147, 1211,
    1243, 1259, 1267, 1271, 1273, 1721, 1753, 1769, 1781, 2039,
    2167, 2231, 2279, 2287, 2291, 2293, 2549, 2741, 2789, 2801,
    2803, 3059, 3283, 3761, 3793, 3817, 4079, 4717, 4781, 4829,
    4843, 5227, 5323, 5609, 5737, 5861, 6343, 6359, 6373, 6629,
    6821, 6869, 7897, 10933] i

set_option maxRecDepth 6000 in
def sixteenCoverTag (u : Fin 257) : ℕ :=
  ![68, 10, 133, 17, 75, 340, 198, 29, 82, 36, 140, 41, 466, 214, 263, 46,
    94, 151, 147, 294, 88, 53, 205, 36, 656, 59, 153, 529, 737, 353, 328, 933,
    396, 877, 159, 894, 111, 611, 212, 317, 115, 649, 165, 122, 118, 305, 270, 59,
    167, 825, 10, 305, 616, 558, 218, 695, 760, 162, 171, 29, 418, 407, 393, 64,
    912, 924, 935, 326, 277, 951, 156, 915, 901, 237, 176, 444, 200, 876, 277, 499,
    806, 829, 626, 254, 452, 255, 845, 432, 756, 927, 719, 553, 971, 283, 335, 65,
    854, 288, 775, 884, 427, 383, 234, 1014, 270, 346, 188, 565, 888, 874, 283, 66,
    800, 825, 506, 495, 990, 498, 236, 67, 921, 488, 483, 450, 472, 449, 448, 0,
    960, 961, 984, 962, 995, 1000, 409, 579, 748, 1010, 478, 1007, 1018, 313, 288, 578,
    795, 362, 376, 53, 700, 858, 782, 502, 746, 895, 939, 372, 263, 800, 342, 577,
    847, 795, 459, 41, 207, 415, 244, 944, 333, 767, 964, 766, 114, 317, 294, 1011,
    789, 364, 712, 956, 688, 749, 389, 403, 668, 439, 789, 838, 423, 412, 400, 576,
    905, 919, 930, 541, 683, 674, 248, 183, 730, 46, 104, 817, 522, 313, 679, 571,
    782, 817, 630, 634, 677, 137, 627, 829, 724, 99, 623, 382, 671, 365, 908, 421,
    840, 865, 225, 17, 665, 571, 144, 548, 717, 565, 600, 806, 659, 663, 606, 558,
    775, 726, 978, 553, 652, 548, 594, 541, 710, 852, 587, 529, 645, 522, 580, 0,
    0] u

def sixteenCoverIndex (u : Fin 257) : Fin 64 := ⟨sixteenCoverTag u%64,Nat.mod_lt _ (by decide)⟩

def sixteenCoverShift (u : Fin 257) : Fin 16 :=
  ⟨sixteenCoverTag u/64%16,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem sixteen_normalized_chart : ∀ u : Fin 257, Nat.gcd (sixteenNormalized u) 65535=1 →
    sixteenNormalized u=65534 ∨ sixteenNormalized u=65279 ∨
    sixteenNormalized u=(2^(sixteenCoverShift u).val*sixteenBadRep (sixteenCoverIndex u))%65535 ∨
    (sixteenNormalized u*sixteenBadRep (sixteenCoverIndex u))%65535=2^(sixteenCoverShift u).val := by
  decide +kernel

theorem sixteen_all_admissible_standard_of_exclusions
    (hbad : ∀ i : Fin 64, 4<diffUnif 16 (sixteenBadRep i)) {d : ℕ}
    (hd : d ∈ (Finset.Icc 1 (2^16-2)).filter (fun j => j.gcd (2^16-1)=1 ∧ diffUnif 16 j=4)) :
    orbit 16 d = orbit 16 65534 := by
  obtain ⟨e,he,t,hn⟩ := canonical_minus_one_mod_255 (n := 16) (by decide) (by decide) hd
  obtain ⟨hI,hcop,hdu⟩ := Finset.mem_filter.mp (admissible_orbit_stable (by decide : 2≤16) d hd he)
  have hbd := Finset.mem_Icc.mp hI
  change 1≤e ∧ e≤65534 at hbd
  let u : Fin 257 := ⟨e/255, by omega⟩
  have eu : sixteenNormalized u=e := by
    change 255*(e/255)+254=e
    omega
  have hu : Nat.gcd (sixteenNormalized u) 65535=1 := by rw [eu]; exact hcop
  have hc := sixteen_normalized_chart u hu
  rw [eu] at hc
  apply (orbit_eq_of_mem (by decide : 0<16) he).symm.trans
  rcases hc with hc | hc | hc
  · rw [hc]
  · rw [hc]
    exact orbit_eq_of_mem (by decide : 0<16) (by decide +kernel : 65279∈orbit 16 65534)
  · have hpos : ∀ i : Fin 64, sixteenBadRep i≠0 := by decide +kernel
    have hs := diffUnif_eq_of_frobenius_or_inverse_residue (t := 16)
      (r := sixteenBadRep (sixteenCoverIndex u)) (j := (sixteenCoverShift u).val)
      (by decide) (by omega : e≠0) (hpos _) (sixteenCoverShift u).isLt hc
    have hh := hbad (sixteenCoverIndex u)
    omega

theorem sixteen_exact_of_exclusions (hbad : ∀ i : Fin 64, 4<diffUnif 16 (sixteenBadRep i)) :
    a 16=1 := by
  let S := ((Finset.Icc 1 (2^16-2)).filter
    (fun d => Nat.gcd d (2^16-1)=1 ∧ diffUnif 16 d=4)).image (orbit 16)
  have heq : S={orbit 16 65534} := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_singleton.mpr (sixteen_all_admissible_standard_of_exclusions hbad hd)
    · intro z hz
      have h := Finset.mem_singleton.mp hz
      rw [h]
      exact inverse_orbit_mem (by decide : 2≤16) (by decide)
  change S.card=1
  rw [heq,Finset.card_singleton]

end

end MathFleet.W23.A401119
