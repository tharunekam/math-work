import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Kasami256
import Mathlib

namespace MathFleet.W23.A401119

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
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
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
      _ = ((b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) + 1) * ((b ^ 2 * t + b ^ 3) + 1) * ((b * t) + 1) + (b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) * (b ^ 2 * t + b ^ 3) * (b * t) := by rw [s2, s1]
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
      _ = ((b ^ 3 * t + 1) + 1) * ((b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) + 1) * ((b ^ 2 * t + b) + 1) + (b ^ 3 * t + 1) * (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) * (b ^ 2 * t + b) := by rw [s2, s1]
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
      _ = ((b ^ 2 * t + b * t + t + b) + 1) * ((b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) + 1) * ((b ^ 2 * t + b * t + b) + 1) + (b ^ 2 * t + b * t + t + b) * (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) * (b ^ 2 * t + b * t + b) := by rw [s2, s1]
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
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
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
      _ = ((b) + 1) * ((b ^ 3 + b ^ 2 + b + 1) + 1) * ((b ^ 2) + 1) + (b) * (b ^ 3 + b ^ 2 + b + 1) * (b ^ 2) := by rw [s3, s1]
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
      _ = ((t + b ^ 2 + b) + 1) * ((t) + 1) * ((t + b ^ 3) + 1) + (t + b ^ 2 + b) * (t) * (t + b ^ 3) := by rw [s3, s1]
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
      _ = ((t + b ^ 3 + b ^ 2 + b) + 1) * ((t + b ^ 2) + 1) * ((t + b ^ 3 + b) + 1) + (t + b ^ 3 + b ^ 2 + b) * (t + b ^ 2) * (t + b ^ 3 + b) := by rw [s3, s1]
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
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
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
      _ = ((t + b + 1) + 1) * ((t + b ^ 3 + 1) + 1) * ((t + b) + 1) * ((t) + 1) + (t + b + 1) * (t + b ^ 3 + 1) * (t + b) * (t) := by rw [s5, s3, s1]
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
      _ = ((t + 1) + 1) * ((t + b ^ 2 + b) + 1) * ((t) + 1) * ((t + b ^ 3) + 1) + (t + 1) * (t + b ^ 2 + b) * (t) * (t + b ^ 3) := by rw [s5, s3, s1]
      _ = _ := by linear_combination (2 * t ^ 2 + 2 * b ^ 3 * t + 2 * b ^ 2 * t + 2 * b * t + 4 * t + 2 * b ^ 5 + 2 * b ^ 4 + 3 * b ^ 3 + 3 * b ^ 2 + 5 * b + 5) * ht + (2 * b * t + 2 * t + 2 * b ^ 2 + 2 * b + 1) * hb + (b ^ 2 + 2 * b) * hchar
  · apply hneq (c := b ^ 3 + b ^ 2 + b + 1)
    linear_combination (-b ^ 3 - b ^ 2 - b - 1) * ht + (-1) * hb
  · apply hneq (c := b ^ 2)
    linear_combination (-b ^ 2) * ht + (-2 * b * t + 2 * t - b ^ 4 + b ^ 3 - b + 1) * hb + (-t - b ^ 3 - 1) * hchar
  · apply hneq (c := b + 1)
    linear_combination (-2 * t - b ^ 3 + b - 1) * hb + (b ^ 2 * t + b * t + t) * hchar

end MathFleet.W23.A401119
