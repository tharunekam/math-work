import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import Mathlib

/-! Source-preserving bounded research integration for oeis-a401119 (@max-otc). Joint degree-eight and degree-twelve projection, normalized finite arithmetic, and the exact 361-representative cover. -/

namespace MathFleet.W23.A401119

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

theorem twelve_upper_of_residual_exclusions
    (hex : ∀ r ∈ twelveClassReps, 4 < diffUnif 12 r) : a 12 ≤ 3 := by
  classical
  let S := ((Finset.Icc 1 (2^12-2)).filter
    (fun d => Nat.gcd d (2^12-1)=1 ∧ diffUnif 12 d=4)).image (orbit 12)
  have hs : S ⊆ twelvePositiveOrbits := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hdr,hc,hf⟩ := Finset.mem_filter.mp hd
    exact twelve_unit_orbit_of_residual_exclusions hex hdr hc hf
  change S.card ≤ 3
  exact (Finset.card_le_card hs).trans_eq twelve_positive_card

end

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

def crt24TwelveResidues : Finset ℕ :=
  (orbit 12 73 ∪ orbit 12 731) ∪ orbit 12 2047

def crt24Seeds : Finset ℕ := {69614, 49724, 39779}

def crt24Residues : Finset ℕ :=
  crt24TwelveResidues.biUnion (fun r =>
    ((Finset.range 17).filter (fun j => (r + 4095 * j) % 255 ∈ orbit 8 254)).image
      (fun j => r + 4095 * j))

def crt24LocalOrbit (s : ℕ) : Finset ℕ :=
  (Finset.range 24).image (fun k => (2 ^ k * s) % 69615)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem crt24_residues_exact_orbits :
    crt24Residues = (crt24LocalOrbit 69614 ∪ crt24LocalOrbit 49724) ∪ crt24LocalOrbit 39779 := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem crt24_three_orbit_count : crt24Residues.card = 72 := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem crt24_rotation_table :
    crt24Residues.filter (fun r => ∃ k : Fin 24, (2 ^ k.val * r) % 69615 ∈ crt24Seeds)
      = crt24Residues := by
  decide +kernel

theorem crt24_recombine (d : ℕ) (h12 : d % 4095 ∈ crt24TwelveResidues)
    (h8 : d % 255 ∈ orbit 8 254) : d % 69615 ∈ crt24Residues := by
  let r := d % 4095
  let j := d / 4095 % 17
  have hrepr : d % 69615 = r + 4095 * j := Nat.mod_mul (a := 4095) (b := 17) (x := d)
  have hj : j ∈ Finset.range 17 := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hm : (r + 4095 * j) % 255 = d % 255 := by
    rw [← hrepr]
    exact Nat.mod_mod_of_dvd _ (by decide : 255 ∣ 69615)
  apply Finset.mem_biUnion.mpr
  refine ⟨r, h12, Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, ?_⟩, hrepr.symm⟩⟩
  rwa [hm]

theorem crt24_rotates_to_seed (d : ℕ) (h : d % 69615 ∈ crt24Residues) :
    ∃ k : Fin 24, (2 ^ k.val * d) % 69615 ∈ crt24Seeds := by
  have ht : d % 69615 ∈ crt24Residues.filter
      (fun r => ∃ k : Fin 24, (2 ^ k.val * r) % 69615 ∈ crt24Seeds) := by
    rw [crt24_rotation_table]
    exact h
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp ht).2
  exact ⟨k, by simpa only [Nat.mul_mod_mod] using hk⟩

def crt24NormalizedLifts : Finset ℕ :=
  crt24Seeds.biUnion (fun s => (Finset.range 241).image (fun j => s + 69615 * j))

def crt24NormalizedUnits : Finset ℕ :=
  crt24NormalizedLifts.filter (fun d => Nat.Coprime d 16777215)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem crt24_normalized_lift_card : crt24NormalizedLifts.card = 723 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem crt24_normalized_unit_card : crt24NormalizedUnits.card = 720 := by decide +kernel

theorem crt24_mem_normalized_units {d : ℕ} (hd : d < 16777215)
    (hc : Nat.Coprime d 16777215) (hs : d % 69615 ∈ crt24Seeds) :
    d ∈ crt24NormalizedUnits := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨d % 69615, hs, Finset.mem_image.mpr
    ⟨d / 69615, Finset.mem_range.mpr (by omega), ?_⟩⟩, hc⟩
  exact Nat.mod_add_div d 69615

theorem crt24_modulus_totient : Nat.totient 69615 = 27648 := by
  calc
    Nat.totient 69615 = (((Nat.totient 9 * Nat.totient 5) * Nat.totient 7) *
        Nat.totient 13) * Nat.totient 17 := by
      rw [show 69615 = 4095 * 17 by decide, Nat.totient_mul (by decide : Nat.Coprime 4095 17),
        show 4095 = 315 * 13 by decide, Nat.totient_mul (by decide : Nat.Coprime 315 13),
        show 315 = 45 * 7 by decide, Nat.totient_mul (by decide : Nat.Coprime 45 7),
        show 45 = 9 * 5 by decide, Nat.totient_mul (by decide : Nat.Coprime 9 5)]
    _ = 27648 := by decide +kernel

theorem crt24_one_in_three_hundred_eighty_four :
    Nat.totient 69615 = 384 * crt24Residues.card := by
  rw [crt24_modulus_totient, crt24_three_orbit_count]

end

section

def crt24Inverse241 (r : ℕ) : ℕ :=
  ([0, 1, 121, 161, 181, 193, 201, 69, 211, 134, 217, 22, 221, 204, 155, 225, 226, 156, 67, 203, 229, 23, 11, 21, 231, 135, 102, 125, 198, 133, 233, 70, 113, 168, 78, 62, 154, 228, 222, 68, 235, 194, 132, 213, 126, 75, 131, 200, 236, 182, 188, 52, 51, 191, 183, 149, 99, 148, 187, 192, 237, 162, 35, 88, 177, 89, 84, 18, 39, 7, 31, 129, 77, 208, 114, 45, 111, 72, 34, 180, 238, 122, 97, 151, 66, 224, 227, 205, 63, 65, 158, 98, 186, 184, 100, 137, 118, 82, 91, 56, 94, 105, 26, 117, 146, 101, 216, 232, 212, 199, 195, 76, 170, 32, 74, 197, 214, 103, 96, 160, 239, 2, 81, 145, 138, 27, 44, 167, 209, 71, 165, 46, 42, 29, 9, 25, 140, 95, 124, 215, 136, 147, 185, 150, 159, 123, 104, 141, 57, 55, 143, 83, 176, 178, 36, 14, 17, 175, 90, 144, 119, 3, 61, 207, 169, 130, 196, 127, 33, 164, 112, 210, 234, 202, 223, 157, 152, 64, 153, 206, 79, 4, 49, 54, 93, 142, 92, 58, 50, 190, 189, 53, 59, 5, 41, 110, 166, 115, 28, 109, 47, 6, 173, 19, 13, 87, 179, 163, 73, 128, 171, 8, 108, 43, 116, 139, 106, 10, 220, 230, 218, 12, 38, 174, 85, 15, 16, 86, 37, 20, 219, 24, 107, 30, 172, 40, 48, 60, 80, 120, 240] : List ℕ).getD r 0

def crt24Partner (d : ℕ) : ℕ :=
  let s := d % 69615
  let t := if s = 49724 then 39779 else if s = 39779 then 49724 else 69614
  let u := crt24Inverse241 (d % 241)
  t + 69615 * (((u + 241 - t % 241) * 163) % 241)

def crt24PartnerValid (d : ℕ) : Prop :=
  crt24Partner d < 16777215 ∧ crt24Partner d % 69615 ∈ crt24Seeds ∧
    Nat.Coprime (crt24Partner d) 16777215 ∧ (d * crt24Partner d) % 16777215 = 1 ∧
    crt24Partner (crt24Partner d) = d

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem crt24_partner_table :
    crt24NormalizedUnits.filter (fun d =>
      crt24Partner d < 16777215 ∧ crt24Partner d % 69615 ∈ crt24Seeds ∧
      Nat.Coprime (crt24Partner d) 16777215 ∧ (d * crt24Partner d) % 16777215 = 1 ∧
      crt24Partner (crt24Partner d) = d) = crt24NormalizedUnits := by
  decide +kernel

theorem crt24_partner_valid {d : ℕ} (hd : d ∈ crt24NormalizedUnits) : crt24PartnerValid d := by
  have h := hd
  rw [← crt24_partner_table] at h
  exact (Finset.mem_filter.mp h).2

def crt24PairRepresentatives : Finset ℕ :=
  crt24NormalizedUnits.filter (fun d => d ≤ crt24Partner d)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem crt24_pair_representative_card : crt24PairRepresentatives.card = 361 := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem crt24_self_partners :
    crt24NormalizedUnits.filter (fun d => crt24Partner d = d) = {5917274, 16777214} := by
  decide +kernel

theorem crt24_pair_covers {d : ℕ} (hd : d ∈ crt24NormalizedUnits) :
    ∃ r ∈ crt24PairRepresentatives, d = r ∨ (d * r) % 16777215 = 1 := by
  obtain ⟨hr, hs, hc, hprod, hinv⟩ := crt24_partner_valid hd
  by_cases hle : d ≤ crt24Partner d
  · exact ⟨d, Finset.mem_filter.mpr ⟨hd, hle⟩, Or.inl rfl⟩
  · refine ⟨crt24Partner d, Finset.mem_filter.mpr
      ⟨crt24_mem_normalized_units hr hc hs, ?_⟩, Or.inr hprod⟩
    rw [hinv]
    omega

end

section

variable {K : Type*} [Field K] [CharP K 2]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_341 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^341+x^341=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 4082)^1=V 4082 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 4082 4082 4082 2129 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_4 := phi13_pow_step ι ζ hζ 4082 2129 2129 3326 2 2 p0_2 p0_2 (by decide +kernel)
  have p0_5 := phi13_pow_step ι ζ hζ 4082 3326 4082 372 4 1 p0_4 p0_1 (by decide +kernel)
  have p0_10 := phi13_pow_step ι ζ hζ 4082 372 372 2791 5 5 p0_5 p0_5 (by decide +kernel)
  have p0_20 := phi13_pow_step ι ζ hζ 4082 2791 2791 2504 10 10 p0_10 p0_10 (by decide +kernel)
  have p0_21 := phi13_pow_step ι ζ hζ 4082 2504 4082 1103 20 1 p0_20 p0_1 (by decide +kernel)
  have p0_42 := phi13_pow_step ι ζ hζ 4082 1103 1103 3882 21 21 p0_21 p0_21 (by decide +kernel)
  have p0_84 := phi13_pow_step ι ζ hζ 4082 3882 3882 1772 42 42 p0_42 p0_42 (by decide +kernel)
  have p0_85 := phi13_pow_step ι ζ hζ 4082 1772 4082 2379 84 1 p0_84 p0_1 (by decide +kernel)
  have p0_170 := phi13_pow_step ι ζ hζ 4082 2379 2379 3506 85 85 p0_85 p0_85 (by decide +kernel)
  have p0_340 := phi13_pow_step ι ζ hζ 4082 3506 3506 1934 170 170 p0_170 p0_170 (by decide +kernel)
  have p0_341 := phi13_pow_step ι ζ hζ 4082 1934 4082 1536 340 1 p0_340 p0_1 (by decide +kernel)
  have p1_1 : (V 4083)^1=V 4083 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 4083 4083 4083 2128 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_4 := phi13_pow_step ι ζ hζ 4083 2128 2128 3327 2 2 p1_2 p1_2 (by decide +kernel)
  have p1_5 := phi13_pow_step ι ζ hζ 4083 3327 4083 633 4 1 p1_4 p1_1 (by decide +kernel)
  have p1_10 := phi13_pow_step ι ζ hζ 4083 633 633 2718 5 5 p1_5 p1_5 (by decide +kernel)
  have p1_20 := phi13_pow_step ι ζ hζ 4083 2718 2718 886 10 10 p1_10 p1_10 (by decide +kernel)
  have p1_21 := phi13_pow_step ι ζ hζ 4083 886 4083 2092 20 1 p1_20 p1_1 (by decide +kernel)
  have p1_42 := phi13_pow_step ι ζ hζ 4083 2092 2092 1616 21 21 p1_21 p1_21 (by decide +kernel)
  have p1_84 := phi13_pow_step ι ζ hζ 4083 1616 1616 3679 42 42 p1_42 p1_42 (by decide +kernel)
  have p1_85 := phi13_pow_step ι ζ hζ 4083 3679 4083 854 84 1 p1_84 p1_1 (by decide +kernel)
  have p1_170 := phi13_pow_step ι ζ hζ 4083 854 854 3779 85 85 p1_85 p1_85 (by decide +kernel)
  have p1_340 := phi13_pow_step ι ζ hζ 4083 3779 3779 3416 170 170 p1_170 p1_170 (by decide +kernel)
  have p1_341 := phi13_pow_step ι ζ hζ 4083 3416 4083 1777 340 1 p1_340 p1_1 (by decide +kernel)
  have p2_1 : (V 2926)^1=V 2926 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 2926 2926 2926 2435 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_4 := phi13_pow_step ι ζ hζ 2926 2435 2435 527 2 2 p2_2 p2_2 (by decide +kernel)
  have p2_5 := phi13_pow_step ι ζ hζ 2926 527 2926 2096 4 1 p2_4 p2_1 (by decide +kernel)
  have p2_10 := phi13_pow_step ι ζ hζ 2926 2096 2096 1792 5 5 p2_5 p2_5 (by decide +kernel)
  have p2_20 := phi13_pow_step ι ζ hζ 2926 1792 1792 168 10 10 p2_10 p2_10 (by decide +kernel)
  have p2_21 := phi13_pow_step ι ζ hζ 2926 168 2926 404 20 1 p2_20 p2_1 (by decide +kernel)
  have p2_42 := phi13_pow_step ι ζ hζ 2926 404 404 282 21 21 p2_21 p2_21 (by decide +kernel)
  have p2_84 := phi13_pow_step ι ζ hζ 2926 282 282 332 42 42 p2_42 p2_42 (by decide +kernel)
  have p2_85 := phi13_pow_step ι ζ hζ 2926 332 2926 774 84 1 p2_84 p2_1 (by decide +kernel)
  have p2_170 := phi13_pow_step ι ζ hζ 2926 774 774 60 85 85 p2_85 p2_85 (by decide +kernel)
  have p2_340 := phi13_pow_step ι ζ hζ 2926 60 60 1360 170 170 p2_170 p2_170 (by decide +kernel)
  have p2_341 := phi13_pow_step ι ζ hζ 2926 1360 2926 1466 340 1 p2_340 p2_1 (by decide +kernel)
  have p3_1 : (V 2927)^1=V 2927 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 2927 2927 2927 2434 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_4 := phi13_pow_step ι ζ hζ 2927 2434 2434 526 2 2 p3_2 p3_2 (by decide +kernel)
  have p3_5 := phi13_pow_step ι ζ hζ 2927 526 2927 336 4 1 p3_4 p3_1 (by decide +kernel)
  have p3_10 := phi13_pow_step ι ζ hζ 2927 336 336 3831 5 5 p3_5 p3_5 (by decide +kernel)
  have p3_20 := phi13_pow_step ι ζ hζ 2927 3831 3831 2120 10 10 p3_10 p3_10 (by decide +kernel)
  have p3_21 := phi13_pow_step ι ζ hζ 2927 2120 2927 1416 20 1 p3_20 p3_1 (by decide +kernel)
  have p3_42 := phi13_pow_step ι ζ hζ 2927 1416 1416 202 21 21 p3_21 p3_21 (by decide +kernel)
  have p3_84 := phi13_pow_step ι ζ hζ 2927 202 202 4025 42 42 p3_42 p3_42 (by decide +kernel)
  have p3_85 := phi13_pow_step ι ζ hζ 2927 4025 2927 2813 84 1 p3_84 p3_1 (by decide +kernel)
  have p3_170 := phi13_pow_step ι ζ hζ 2927 2813 2813 2188 85 85 p3_85 p3_85 (by decide +kernel)
  have p3_340 := phi13_pow_step ι ζ hζ 2927 2188 2188 594 170 170 p3_170 p3_170 (by decide +kernel)
  have p3_341 := phi13_pow_step ι ζ hζ 2927 594 2927 1355 340 1 p3_340 p3_1 (by decide +kernel)
  have p4_1 : (V 118)^1=V 118 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 118 118 118 2795 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_4 := phi13_pow_step ι ζ hζ 118 2795 2795 2456 2 2 p4_2 p4_2 (by decide +kernel)
  have p4_5 := phi13_pow_step ι ζ hζ 118 2456 118 1584 4 1 p4_4 p4_1 (by decide +kernel)
  have p4_10 := phi13_pow_step ι ζ hζ 118 1584 1584 1440 5 5 p4_5 p4_5 (by decide +kernel)
  have p4_20 := phi13_pow_step ι ζ hζ 118 1440 1440 1162 10 10 p4_10 p4_10 (by decide +kernel)
  have p4_21 := phi13_pow_step ι ζ hζ 118 1162 118 83 20 1 p4_20 p4_1 (by decide +kernel)
  have p4_42 := phi13_pow_step ι ζ hζ 118 83 83 3834 21 21 p4_21 p4_21 (by decide +kernel)
  have p4_84 := phi13_pow_step ι ζ hζ 118 3834 3834 2073 42 42 p4_42 p4_42 (by decide +kernel)
  have p4_85 := phi13_pow_step ι ζ hζ 118 2073 118 2884 84 1 p4_84 p4_1 (by decide +kernel)
  have p4_170 := phi13_pow_step ι ζ hζ 118 2884 2884 3527 85 85 p4_85 p4_85 (by decide +kernel)
  have p4_340 := phi13_pow_step ι ζ hζ 118 3527 3527 3424 170 170 p4_170 p4_170 (by decide +kernel)
  have p4_341 := phi13_pow_step ι ζ hζ 118 3424 118 3408 340 1 p4_340 p4_1 (by decide +kernel)
  have p5_1 : (V 119)^1=V 119 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 119 119 119 2794 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_4 := phi13_pow_step ι ζ hζ 119 2794 2794 2457 2 2 p5_2 p5_2 (by decide +kernel)
  have p5_5 := phi13_pow_step ι ζ hζ 119 2457 119 4063 4 1 p5_4 p5_1 (by decide +kernel)
  have p5_10 := phi13_pow_step ι ζ hζ 119 4063 4063 3072 5 5 p5_5 p5_5 (by decide +kernel)
  have p5_20 := phi13_pow_step ι ζ hζ 119 3072 3072 640 10 10 p5_10 p5_10 (by decide +kernel)
  have p5_21 := phi13_pow_step ι ζ hζ 119 640 119 2681 20 1 p5_20 p5_1 (by decide +kernel)
  have p5_42 := phi13_pow_step ι ζ hζ 119 2681 2681 2206 21 21 p5_21 p5_21 (by decide +kernel)
  have p5_84 := phi13_pow_step ι ζ hζ 119 2206 2206 854 42 42 p5_42 p5_42 (by decide +kernel)
  have p5_85 := phi13_pow_step ι ζ hζ 119 854 119 646 84 1 p5_84 p5_1 (by decide +kernel)
  have p5_170 := phi13_pow_step ι ζ hζ 119 646 646 54 85 85 p5_85 p5_85 (by decide +kernel)
  have p5_340 := phi13_pow_step ι ζ hζ 119 54 54 1300 170 170 p5_170 p5_170 (by decide +kernel)
  have p5_341 := phi13_pow_step ι ζ hζ 119 1300 119 3489 340 1 p5_340 p5_1 (by decide +kernel)
  have a0 : V 4082+1=V 4083 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 4082 1 4083 (by decide +kernel)
  have d0 : (V 4082+1)^341+(V 4082)^341=V 241 := by
    rw [a0]
    change (phi13WordVal ι ζ 4083)^341+(phi13WordVal ι ζ 4082)^341=phi13WordVal ι ζ 241
    rw [p1_341,p0_341]
    exact phi13_add_words ι ζ 1777 1536 241 (by decide +kernel)
  have d1 : (V 4083+1)^341+(V 4083)^341=V 241 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 2926+1=V 2927 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 2926 1 2927 (by decide +kernel)
  have d2 : (V 2926+1)^341+(V 2926)^341=V 241 := by
    rw [a2]
    change (phi13WordVal ι ζ 2927)^341+(phi13WordVal ι ζ 2926)^341=phi13WordVal ι ζ 241
    rw [p3_341,p2_341]
    exact phi13_add_words ι ζ 1355 1466 241 (by decide +kernel)
  have d3 : (V 2927+1)^341+(V 2927)^341=V 241 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 118+1=V 119 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 118 1 119 (by decide +kernel)
  have d4 : (V 118+1)^341+(V 118)^341=V 241 := by
    rw [a4]
    change (phi13WordVal ι ζ 119)^341+(phi13WordVal ι ζ 118)^341=phi13WordVal ι ζ 241
    rw [p5_341,p4_341]
    exact phi13_add_words ι ζ 3489 3408 241 (by decide +kernel)
  have d5 : (V 119+1)^341+(V 119)^341=V 241 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 4082,V 4083,V 2926,V 2927,V 118,V 119]
  have hmem (i : Fin 6) : (f i+1)^341+(f i)^341=V 241 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 4083 4082 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 2926 4082 1180 3047 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 2926 4083 1181 919 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 2927 4082 1181 919 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 2927 4083 1180 3047 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 2927 2926 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 118 4082 3972 2740 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 118 4083 3973 769 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 118 2926 2840 1807 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 118 2927 2841 577 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 119 4082 3973 769 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 119 4083 3972 2740 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 119 2926 2841 577 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 119 2927 2840 1807 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 119 118 1 1 (by decide +kernel) (by decide +kernel)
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
  exact ⟨V 241,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_59 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^59+x^59=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 6)^1=V 6 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 6 6 6 20 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 6 20 6 120 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 6 120 120 2751 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_7 := phi13_pow_step ι ζ hζ 6 2751 6 124 6 1 p0_6 p0_1 (by decide +kernel)
  have p0_14 := phi13_pow_step ι ζ hζ 6 124 124 2735 7 7 p0_7 p0_7 (by decide +kernel)
  have p0_28 := phi13_pow_step ι ζ hζ 6 2735 2735 1655 14 14 p0_14 p0_14 (by decide +kernel)
  have p0_29 := phi13_pow_step ι ζ hζ 6 1655 6 2765 28 1 p0_28 p0_1 (by decide +kernel)
  have p0_58 := phi13_pow_step ι ζ hζ 6 2765 2765 3468 29 29 p0_29 p0_29 (by decide +kernel)
  have p0_59 := phi13_pow_step ι ζ hζ 6 3468 6 3369 58 1 p0_58 p0_1 (by decide +kernel)
  have p1_1 : (V 7)^1=V 7 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 7 7 7 21 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 7 21 7 107 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 7 107 107 3002 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_7 := phi13_pow_step ι ζ hζ 7 3002 7 3544 6 1 p1_6 p1_1 (by decide +kernel)
  have p1_14 := phi13_pow_step ι ζ hζ 7 3544 3544 3125 7 7 p1_7 p1_7 (by decide +kernel)
  have p1_28 := phi13_pow_step ι ζ hζ 7 3125 3125 1937 14 14 p1_14 p1_14 (by decide +kernel)
  have p1_29 := phi13_pow_step ι ζ hζ 7 1937 7 2312 28 1 p1_28 p1_1 (by decide +kernel)
  have p1_58 := phi13_pow_step ι ζ hζ 7 2312 2312 584 29 29 p1_29 p1_29 (by decide +kernel)
  have p1_59 := phi13_pow_step ι ζ hζ 7 584 7 4088 58 1 p1_58 p1_1 (by decide +kernel)
  have p2_1 : (V 264)^1=V 264 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 264 264 264 72 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 264 72 264 2626 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 264 2626 2626 3547 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_7 := phi13_pow_step ι ζ hζ 264 3547 264 2634 6 1 p2_6 p2_1 (by decide +kernel)
  have p2_14 := phi13_pow_step ι ζ hζ 264 2634 2634 3483 7 7 p2_7 p2_7 (by decide +kernel)
  have p2_28 := phi13_pow_step ι ζ hζ 264 3483 3483 975 14 14 p2_14 p2_14 (by decide +kernel)
  have p2_29 := phi13_pow_step ι ζ hζ 264 975 264 3737 28 1 p2_28 p2_1 (by decide +kernel)
  have p2_58 := phi13_pow_step ι ζ hζ 264 3737 3737 995 29 29 p2_29 p2_29 (by decide +kernel)
  have p2_59 := phi13_pow_step ι ζ hζ 264 995 264 1016 58 1 p2_58 p2_1 (by decide +kernel)
  have p3_1 : (V 265)^1=V 265 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 265 265 265 73 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 265 73 265 2819 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 265 2819 2819 557 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_7 := phi13_pow_step ι ζ hζ 265 557 265 427 6 1 p3_6 p3_1 (by decide +kernel)
  have p3_14 := phi13_pow_step ι ζ hζ 265 427 427 1103 7 7 p3_7 p3_7 (by decide +kernel)
  have p3_28 := phi13_pow_step ι ζ hζ 265 1103 1103 3882 14 14 p3_14 p3_14 (by decide +kernel)
  have p3_29 := phi13_pow_step ι ζ hζ 265 3882 265 1023 28 1 p3_28 p3_1 (by decide +kernel)
  have p3_58 := phi13_pow_step ι ζ hζ 265 1023 1023 2688 29 29 p3_29 p3_29 (by decide +kernel)
  have p3_59 := phi13_pow_step ι ζ hζ 265 2688 265 297 58 1 p3_58 p3_1 (by decide +kernel)
  have p4_1 : (V 1056)^1=V 1056 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 1056 1056 1056 1152 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 1056 1152 1056 3947 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 1056 3947 3947 2322 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_7 := phi13_pow_step ι ζ hζ 1056 2322 1056 2923 6 1 p4_6 p4_1 (by decide +kernel)
  have p4_14 := phi13_pow_step ι ζ hζ 1056 2923 2923 2450 7 7 p4_7 p4_7 (by decide +kernel)
  have p4_28 := phi13_pow_step ι ζ hζ 1056 2450 2450 782 14 14 p4_14 p4_14 (by decide +kernel)
  have p4_29 := phi13_pow_step ι ζ hζ 1056 782 1056 1629 28 1 p4_28 p4_1 (by decide +kernel)
  have p4_58 := phi13_pow_step ι ζ hζ 1056 1629 1629 3598 29 29 p4_29 p4_29 (by decide +kernel)
  have p4_59 := phi13_pow_step ι ζ hζ 1056 3598 1056 2032 58 1 p4_58 p4_1 (by decide +kernel)
  have p5_1 : (V 1057)^1=V 1057 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 1057 1057 1057 1153 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 1057 1153 1057 4042 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 1057 4042 4042 3345 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_7 := phi13_pow_step ι ζ hζ 1057 3345 1057 2718 6 1 p5_6 p5_1 (by decide +kernel)
  have p5_14 := phi13_pow_step ι ζ hζ 1057 2718 2718 886 7 7 p5_7 p5_7 (by decide +kernel)
  have p5_28 := phi13_pow_step ι ζ hζ 1057 886 886 2755 14 14 p5_14 p5_14 (by decide +kernel)
  have p5_29 := phi13_pow_step ι ζ hζ 1057 2755 1057 14 28 1 p5_28 p5_1 (by decide +kernel)
  have p5_58 := phi13_pow_step ι ζ hζ 1057 14 14 84 29 29 p5_29 p5_29 (by decide +kernel)
  have p5_59 := phi13_pow_step ι ζ hζ 1057 84 1057 1313 58 1 p5_58 p5_1 (by decide +kernel)
  have a0 : V 6+1=V 7 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 6 1 7 (by decide +kernel)
  have d0 : (V 6+1)^59+(V 6)^59=V 721 := by
    rw [a0]
    change (phi13WordVal ι ζ 7)^59+(phi13WordVal ι ζ 6)^59=phi13WordVal ι ζ 721
    rw [p1_59,p0_59]
    exact phi13_add_words ι ζ 4088 3369 721 (by decide +kernel)
  have d1 : (V 7+1)^59+(V 7)^59=V 721 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 264+1=V 265 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 264 1 265 (by decide +kernel)
  have d2 : (V 264+1)^59+(V 264)^59=V 721 := by
    rw [a2]
    change (phi13WordVal ι ζ 265)^59+(phi13WordVal ι ζ 264)^59=phi13WordVal ι ζ 721
    rw [p3_59,p2_59]
    exact phi13_add_words ι ζ 297 1016 721 (by decide +kernel)
  have d3 : (V 265+1)^59+(V 265)^59=V 721 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 1056+1=V 1057 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 1056 1 1057 (by decide +kernel)
  have d4 : (V 1056+1)^59+(V 1056)^59=V 721 := by
    rw [a4]
    change (phi13WordVal ι ζ 1057)^59+(phi13WordVal ι ζ 1056)^59=phi13WordVal ι ζ 721
    rw [p5_59,p4_59]
    exact phi13_add_words ι ζ 1313 2032 721 (by decide +kernel)
  have d5 : (V 1057+1)^59+(V 1057)^59=V 721 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 6,V 7,V 264,V 265,V 1056,V 1057]
  have hmem (i : Fin 6) : (f i+1)^59+(f i)^59=V 721 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 7 6 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 264 6 270 2673 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 264 7 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 265 6 271 1273 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 265 7 270 2673 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 265 264 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 1056 6 1062 3878 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 1056 7 1063 1386 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 1056 264 1320 1513 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 1056 265 1321 2040 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 1057 6 1063 1386 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 1057 7 1062 3878 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 1057 264 1321 2040 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 1057 265 1320 1513 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 1057 1056 1 1 (by decide +kernel) (by decide +kernel)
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
  exact ⟨V 721,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem phi13_six_97 (ι : ZMod 2 →+* K) (ζ : K) (hζ : ζ^12=1+ζ+ζ^2+ζ^3+ζ^4+ζ^5+ζ^6+ζ^7+ζ^8+ζ^9+ζ^10+ζ^11) :
    ∃ b : K, Nonempty (Fin 6 ↪ {x : K | (x+1)^97+x^97=b}) := by
  let V:=phi13WordVal ι ζ
  have p0_1 : (V 258)^1=V 258 := pow_one _
  have p0_2 := phi13_pow_step ι ζ hζ 258 258 258 12 1 1 p0_1 p0_1 (by decide +kernel)
  have p0_3 := phi13_pow_step ι ζ hζ 258 12 258 3096 2 1 p0_2 p0_1 (by decide +kernel)
  have p0_6 := phi13_pow_step ι ζ hζ 258 3096 3096 960 3 3 p0_3 p0_3 (by decide +kernel)
  have p0_12 := phi13_pow_step ι ζ hζ 258 960 960 4053 6 6 p0_6 p0_6 (by decide +kernel)
  have p0_24 := phi13_pow_step ι ζ hζ 258 4053 4053 3140 12 12 p0_12 p0_12 (by decide +kernel)
  have p0_48 := phi13_pow_step ι ζ hζ 258 3140 3140 3439 24 24 p0_24 p0_24 (by decide +kernel)
  have p0_96 := phi13_pow_step ι ζ hζ 258 3439 3439 2338 48 48 p0_48 p0_48 (by decide +kernel)
  have p0_97 := phi13_pow_step ι ζ hζ 258 2338 258 4082 96 1 p0_96 p0_1 (by decide +kernel)
  have p1_1 : (V 259)^1=V 259 := pow_one _
  have p1_2 := phi13_pow_step ι ζ hζ 259 259 259 13 1 1 p1_1 p1_1 (by decide +kernel)
  have p1_3 := phi13_pow_step ι ζ hζ 259 13 259 3351 2 1 p1_2 p1_1 (by decide +kernel)
  have p1_6 := phi13_pow_step ι ζ hζ 259 3351 3351 925 3 3 p1_3 p1_3 (by decide +kernel)
  have p1_12 := phi13_pow_step ι ζ hζ 259 925 925 379 6 6 p1_6 p1_6 (by decide +kernel)
  have p1_24 := phi13_pow_step ι ζ hζ 259 379 379 2738 12 12 p1_12 p1_12 (by decide +kernel)
  have p1_48 := phi13_pow_step ι ζ hζ 259 2738 2738 1830 24 24 p1_24 p1_24 (by decide +kernel)
  have p1_96 := phi13_pow_step ι ζ hζ 259 1830 1830 1212 48 48 p1_48 p1_48 (by decide +kernel)
  have p1_97 := phi13_pow_step ι ζ hζ 259 1212 259 3614 96 1 p1_96 p1_1 (by decide +kernel)
  have p2_1 : (V 3074)^1=V 3074 := pow_one _
  have p2_2 := phi13_pow_step ι ζ hζ 3074 3074 3074 644 1 1 p2_1 p2_1 (by decide +kernel)
  have p2_3 := phi13_pow_step ι ζ hζ 3074 644 3074 2566 2 1 p2_2 p2_1 (by decide +kernel)
  have p2_6 := phi13_pow_step ι ζ hζ 3074 2566 2566 564 3 3 p2_3 p2_3 (by decide +kernel)
  have p2_12 := phi13_pow_step ι ζ hζ 3074 564 564 1328 6 6 p2_6 p2_6 (by decide +kernel)
  have p2_24 := phi13_pow_step ι ζ hζ 3074 1328 1328 1416 12 12 p2_12 p2_12 (by decide +kernel)
  have p2_48 := phi13_pow_step ι ζ hζ 3074 1416 1416 202 24 24 p2_24 p2_24 (by decide +kernel)
  have p2_96 := phi13_pow_step ι ζ hζ 3074 202 202 4025 48 48 p2_48 p2_48 (by decide +kernel)
  have p2_97 := phi13_pow_step ι ζ hζ 3074 4025 3074 3732 96 1 p2_96 p2_1 (by decide +kernel)
  have p3_1 : (V 3075)^1=V 3075 := pow_one _
  have p3_2 := phi13_pow_step ι ζ hζ 3075 3075 3075 645 1 1 p3_1 p3_1 (by decide +kernel)
  have p3_3 := phi13_pow_step ι ζ hζ 3075 645 3075 1153 2 1 p3_2 p3_1 (by decide +kernel)
  have p3_6 := phi13_pow_step ι ζ hζ 3075 1153 1153 131 3 3 p3_3 p3_3 (by decide +kernel)
  have p3_12 := phi13_pow_step ι ζ hζ 3075 131 131 7 6 6 p3_6 p3_6 (by decide +kernel)
  have p3_24 := phi13_pow_step ι ζ hζ 3075 7 7 21 12 12 p3_12 p3_12 (by decide +kernel)
  have p3_48 := phi13_pow_step ι ζ hζ 3075 21 21 273 24 24 p3_24 p3_24 (by decide +kernel)
  have p3_96 := phi13_pow_step ι ζ hζ 3075 273 273 265 48 48 p3_48 p3_48 (by decide +kernel)
  have p3_97 := phi13_pow_step ι ζ hζ 3075 265 3075 3960 96 1 p3_96 p3_1 (by decide +kernel)
  have p4_1 : (V 978)^1=V 978 := pow_one _
  have p4_2 := phi13_pow_step ι ζ hζ 978 978 978 3793 1 1 p4_1 p4_1 (by decide +kernel)
  have p4_3 := phi13_pow_step ι ζ hζ 978 3793 978 55 2 1 p4_2 p4_1 (by decide +kernel)
  have p4_6 := phi13_pow_step ι ζ hζ 978 55 55 1301 3 3 p4_3 p4_3 (by decide +kernel)
  have p4_12 := phi13_pow_step ι ζ hζ 978 1301 1301 409 6 6 p4_6 p4_6 (by decide +kernel)
  have p4_24 := phi13_pow_step ι ζ hζ 978 409 409 331 12 12 p4_12 p4_12 (by decide +kernel)
  have p4_48 := phi13_pow_step ι ζ hζ 978 331 331 4018 24 24 p4_24 p4_24 (by decide +kernel)
  have p4_96 := phi13_pow_step ι ζ hζ 978 4018 4018 1966 48 48 p4_48 p4_48 (by decide +kernel)
  have p4_97 := phi13_pow_step ι ζ hζ 978 1966 978 1174 96 1 p4_96 p4_1 (by decide +kernel)
  have p5_1 : (V 979)^1=V 979 := pow_one _
  have p5_2 := phi13_pow_step ι ζ hζ 979 979 979 3792 1 1 p5_1 p5_1 (by decide +kernel)
  have p5_3 := phi13_pow_step ι ζ hζ 979 3792 979 3381 2 1 p5_2 p5_1 (by decide +kernel)
  have p5_6 := phi13_pow_step ι ζ hζ 979 3381 3381 1945 3 3 p5_3 p5_3 (by decide +kernel)
  have p5_12 := phi13_pow_step ι ζ hζ 979 1945 1945 491 6 6 p5_6 p5_6 (by decide +kernel)
  have p5_24 := phi13_pow_step ι ζ hζ 979 491 491 2992 12 12 p5_12 p5_12 (by decide +kernel)
  have p5_48 := phi13_pow_step ι ζ hζ 979 2992 2992 1834 24 24 p5_24 p5_24 (by decide +kernel)
  have p5_96 := phi13_pow_step ι ζ hζ 979 1834 1834 1260 48 48 p5_48 p5_48 (by decide +kernel)
  have p5_97 := phi13_pow_step ι ζ hζ 979 1260 979 1402 96 1 p5_96 p5_1 (by decide +kernel)
  have a0 : V 258+1=V 259 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 258 1 259 (by decide +kernel)
  have d0 : (V 258+1)^97+(V 258)^97=V 492 := by
    rw [a0]
    change (phi13WordVal ι ζ 259)^97+(phi13WordVal ι ζ 258)^97=phi13WordVal ι ζ 492
    rw [p1_97,p0_97]
    exact phi13_add_words ι ζ 3614 4082 492 (by decide +kernel)
  have d1 : (V 259+1)^97+(V 259)^97=V 492 := by
    rw [←a0,CharTwo.add_cancel_right,add_comm,d0]
  have a2 : V 3074+1=V 3075 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 3074 1 3075 (by decide +kernel)
  have d2 : (V 3074+1)^97+(V 3074)^97=V 492 := by
    rw [a2]
    change (phi13WordVal ι ζ 3075)^97+(phi13WordVal ι ζ 3074)^97=phi13WordVal ι ζ 492
    rw [p3_97,p2_97]
    exact phi13_add_words ι ζ 3960 3732 492 (by decide +kernel)
  have d3 : (V 3075+1)^97+(V 3075)^97=V 492 := by
    rw [←a2,CharTwo.add_cancel_right,add_comm,d2]
  have a4 : V 978+1=V 979 := by
    rw [←phi13Word_one ι ζ]
    exact phi13_add_words ι ζ 978 1 979 (by decide +kernel)
  have d4 : (V 978+1)^97+(V 978)^97=V 492 := by
    rw [a4]
    change (phi13WordVal ι ζ 979)^97+(phi13WordVal ι ζ 978)^97=phi13WordVal ι ζ 492
    rw [p5_97,p4_97]
    exact phi13_add_words ι ζ 1402 1174 492 (by decide +kernel)
  have d5 : (V 979+1)^97+(V 979)^97=V 492 := by
    rw [←a4,CharTwo.add_cancel_right,add_comm,d4]
  let f : Fin 6 → K := ![V 258,V 259,V 3074,V 3075,V 978,V 979]
  have hmem (i : Fin 6) : (f i+1)^97+(f i)^97=V 492 := by
    fin_cases i <;> first | exact d0 | exact d1 | exact d2 | exact d3 | exact d4 | exact d5
  have ne1_0 := phi13_ne_words ι ζ hζ 259 258 1 1 (by decide +kernel) (by decide +kernel)
  have ne2_0 := phi13_ne_words ι ζ hζ 3074 258 3328 3738 (by decide +kernel) (by decide +kernel)
  have ne2_1 := phi13_ne_words ι ζ hζ 3074 259 3329 1343 (by decide +kernel) (by decide +kernel)
  have ne3_0 := phi13_ne_words ι ζ hζ 3075 258 3329 1343 (by decide +kernel) (by decide +kernel)
  have ne3_1 := phi13_ne_words ι ζ hζ 3075 259 3328 3738 (by decide +kernel) (by decide +kernel)
  have ne3_2 := phi13_ne_words ι ζ hζ 3075 3074 1 1 (by decide +kernel) (by decide +kernel)
  have ne4_0 := phi13_ne_words ι ζ hζ 978 258 720 3085 (by decide +kernel) (by decide +kernel)
  have ne4_1 := phi13_ne_words ι ζ hζ 978 259 721 3805 (by decide +kernel) (by decide +kernel)
  have ne4_2 := phi13_ne_words ι ζ hζ 978 3074 4048 4041 (by decide +kernel) (by decide +kernel)
  have ne4_3 := phi13_ne_words ι ζ hζ 978 3075 4049 2951 (by decide +kernel) (by decide +kernel)
  have ne5_0 := phi13_ne_words ι ζ hζ 979 258 721 3805 (by decide +kernel) (by decide +kernel)
  have ne5_1 := phi13_ne_words ι ζ hζ 979 259 720 3085 (by decide +kernel) (by decide +kernel)
  have ne5_2 := phi13_ne_words ι ζ hζ 979 3074 4049 2951 (by decide +kernel) (by decide +kernel)
  have ne5_3 := phi13_ne_words ι ζ hζ 979 3075 4048 4041 (by decide +kernel) (by decide +kernel)
  have ne5_4 := phi13_ne_words ι ζ hζ 979 978 1 1 (by decide +kernel) (by decide +kernel)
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
  exact ⟨V 492,⟨⟨fun i => ⟨f i,hmem i⟩,fun _ _ e => hinj (congrArg Subtype.val e)⟩⟩⟩

end

section

open OMA.S_oeis_a401119

theorem power_lt_modulus {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    2 ^ k < 2 ^ n - 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hn)
  by_cases hk0 : k = 0
  · subst k
    simp only [pow_zero]
    omega
  · have htwo : 2 ≤ 2 ^ k := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
        (show 1 ≤ k by omega))
    have hstep : 2 ^ (k + 1) ≤ 2 ^ n :=
      Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
    rw [pow_succ] at hstep
    omega

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

theorem shift_comp (n d i j : ℕ) :
    (2 ^ i * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
      (2 ^ (i + j) * d) % (2 ^ n - 1) := by
  simp only [pow_add, Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

theorem orbit_mod_base (n d : ℕ) :
    orbit n (d % (2 ^ n - 1)) = orbit n d := by
  simp only [orbit, Nat.mul_mod, Nat.mod_mod]

theorem orbit_subset_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e ⊆ orbit n d := by
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(k + j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
  exact (power_index_remainder n d (k + j)).symm.trans (shift_comp n d k j).symm

theorem orbit_eq_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e = orbit n d := by
  have hforward := orbit_subset_of_mem hn he
  apply Finset.Subset.antisymm hforward
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  have hjlt : j < n := Finset.mem_range.mp hj
  have hback : d % (2 ^ n - 1) ∈ orbit n ((2 ^ j * d) % (2 ^ n - 1)) := by
    apply Finset.mem_image.mpr
    refine ⟨(n - j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    calc
      (2 ^ ((n - j) % n) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
          (2 ^ (n - j) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) :=
        (power_index_remainder n ((2 ^ j * d) % (2 ^ n - 1)) (n - j)).symm
      _ = (2 ^ ((n - j) + j) * d) % (2 ^ n - 1) :=
        shift_comp n d (n - j) j
      _ = (2 ^ n * d) % (2 ^ n - 1) := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hjlt)]
      _ = d % (2 ^ n - 1) := by
        simpa only [Nat.ModEq, one_mul] using (power_period n).mul_right d
  simpa only [orbit_mod_base] using orbit_subset_of_mem hn hback

theorem orbit_eq_or_disjoint {n d e : ℕ} (hn : 0 < n) :
    orbit n d = orbit n e ∨ Disjoint (orbit n d) (orbit n e) := by
  by_cases h : orbit n d = orbit n e
  · exact Or.inl h
  · right
    apply Finset.disjoint_left.mpr
    intro x hxd hxe
    exact h ((orbit_eq_of_mem hn hxd).symm.trans (orbit_eq_of_mem hn hxe))

theorem orbit_card {n d : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).card = n := by
  have hcop : Nat.gcd (2 ^ n - 1) d = 1 := by
    simpa only [Nat.gcd_comm] using hd
  have hinj : Set.InjOn (fun k : ℕ => (2 ^ k * d) % (2 ^ n - 1))
      (↑(Finset.range n) : Set ℕ) := by
    intro i hi j hj hij
    have hmod : Nat.ModEq (2 ^ n - 1) (2 ^ i * d) (2 ^ j * d) := hij
    have hcancel := Nat.ModEq.cancel_right_of_coprime hcop hmod
    have heq : (2 : ℕ) ^ i = 2 ^ j :=
      hcancel.eq_of_lt_of_lt
        (power_lt_modulus hn (Finset.mem_range.mp hi))
        (power_lt_modulus hn (Finset.mem_range.mp hj))
    exact Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) heq
  simpa only [orbit, Finset.card_range] using
    (Finset.card_image_of_injOn hinj)

/- Arithmetic for preservation of the canonical admissible exponent domain. -/

theorem two_coprime_mersenne {n : ℕ} (hn : 0 < n) :
    Nat.Coprime 2 (2 ^ n - 1) := by
  apply Nat.coprime_of_mul_modEq_one (2 ^ (n - 1))
  rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact power_period n

theorem orbit_member_coprime {n d e : ℕ} (hn : 0 < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    Nat.gcd e (2 ^ n - 1) = 1 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
  have hprod : Nat.Coprime (2 ^ k * d) (2 ^ n - 1) :=
    Nat.coprime_mul_iff_left.mpr ⟨(two_coprime_mersenne hn).pow_left k, hd⟩
  exact (Nat.mod_modEq (2 ^ k * d) (2 ^ n - 1)).gcd_eq.trans hprod

theorem orbit_member_Icc {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    e ∈ Finset.Icc 1 (2 ^ n - 2) := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hlt : e < 2 ^ n - 1 := by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    exact Nat.mod_lt _ (by omega)
  have hcop := orbit_member_coprime (by omega : 0 < n) hd he
  have hne : e ≠ 0 := by
    intro he0
    rw [he0, Nat.gcd_zero_left] at hcop
    omega
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem inverse_exponent_gcd {n : ℕ} (hn : 2 ≤ n) :
    Nat.gcd (2 ^ n - 2) (2 ^ n - 1) = 1 := by
  have hfour : 4 ≤ 2 ^ n := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have hsucc : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
  change Nat.Coprime (2 ^ n - 2) (2 ^ n - 1)
  rw [hsucc, Nat.coprime_self_add_right]
  exact Nat.coprime_one_right _

end

section

open OMA.S_oeis_a401119

noncomputable def mersenneInverse (n d : ℕ) : ℕ :=
  ((d : ZMod (2 ^ n - 1))⁻¹).val

theorem mersenne_one_lt {n : ℕ} (hn : 2 ≤ n) : 1 < 2 ^ n - 1 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  omega

theorem mersenne_inverse_spec {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.ModEq (2 ^ n - 1) (d * mersenneInverse n d) 1 := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, Nat.cast_one]
  exact ZMod.mul_val_inv hd

theorem mersenne_inverse_lt {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    mersenneInverse n d < 2 ^ n - 1 := by
  have hm := mersenne_one_lt hn
  let : NeZero (2 ^ n - 1) := ⟨by omega⟩
  exact ZMod.val_lt _

theorem mersenne_inverse_pos {n d : ℕ} (hn : 2 ≤ n) (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    0 < mersenneInverse n d := by
  have hm := mersenne_one_lt hn
  have hs := mersenne_inverse_spec hd
  change (d * mersenneInverse n d) % (2 ^ n - 1) = 1 % (2 ^ n - 1) at hs
  by_contra! h
  have hz : mersenneInverse n d = 0 := by omega
  rw [hz, Nat.mul_zero, Nat.zero_mod, Nat.mod_eq_of_lt hm] at hs
  omega

theorem mersenne_inverse_coprime {n d : ℕ} (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    Nat.gcd (mersenneInverse n d) (2 ^ n - 1) = 1 := by
  apply (Nat.coprime_of_mul_modEq_one d ?_).gcd_eq_one
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_inverse_eq_of_modEq {n d e : ℕ} (he : e < 2 ^ n - 1)
    (h : Nat.ModEq (2 ^ n - 1) (d * e) 1) : mersenneInverse n d = e := by
  have hcast : (d : ZMod (2 ^ n - 1)) * (e : ZMod (2 ^ n - 1)) = 1 := by
    simpa only [Nat.cast_mul, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hi := ZMod.inv_eq_of_mul_eq_one _ _ _ hcast
  exact (congrArg ZMod.val hi).trans (ZMod.val_natCast_of_lt he)

theorem mersenne_inverse_involution {n d : ℕ} (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n (mersenneInverse n d) = d := by
  apply mersenne_inverse_eq_of_modEq hdlt
  simpa only [Nat.mul_comm (mersenneInverse n d) d] using mersenne_inverse_spec hd

theorem mersenne_inverse_shift {n d t : ℕ} (hn : 2 ≤ n) (ht : t < n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    mersenneInverse n ((2 ^ t * d) % (2 ^ n - 1)) =
      (2 ^ (n - t) * mersenneInverse n d) % (2 ^ n - 1) := by
  have hm := mersenne_one_lt hn
  apply mersenne_inverse_eq_of_modEq (Nat.mod_lt _ (by omega))
  have hs := (Nat.mod_modEq (2 ^ t * d) (2 ^ n - 1)).mul
    (Nat.mod_modEq (2 ^ (n - t) * mersenneInverse n d) (2 ^ n - 1))
  apply hs.trans
  have he : (2 ^ t * d) * (2 ^ (n - t) * mersenneInverse n d) =
      2 ^ n * (d * mersenneInverse n d) := by
    calc
      _ = 2 ^ (t + (n - t)) * (d * mersenneInverse n d) := by rw [pow_add]; ring
      _ = _ := by rw [show t + (n - t) = n by omega]
  rw [he]
  simpa only [one_mul] using (power_period n).mul (mersenne_inverse_spec hd)

theorem mersenne_inverse_mem_of_mem {n d e : ℕ} (hn : 2 ≤ n)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) (he : e ∈ orbit n d) :
    mersenneInverse n e ∈ orbit n (mersenneInverse n d) := by
  rcases Finset.mem_image.mp he with ⟨t, ht, rfl⟩
  have htlt := Finset.mem_range.mp ht
  apply Finset.mem_image.mpr
  refine ⟨(n - t) % n, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  exact (power_index_remainder n (mersenneInverse n d) (n - t)).symm.trans
    (mersenne_inverse_shift hn htlt hd).symm

theorem mersenne_orbit_member_lt {n d e : ℕ} (hn : 2 ≤ n) (he : e ∈ orbit n d) :
    e < 2 ^ n - 1 := by
  rcases Finset.mem_image.mp he with ⟨t, _ht, rfl⟩
  have hm := mersenne_one_lt hn
  exact Nat.mod_lt _ (by omega)

theorem mersenne_inverse_image_orbit {n d : ℕ} (hn : 2 ≤ n) (hdlt : d < 2 ^ n - 1)
    (hd : Nat.gcd d (2 ^ n - 1) = 1) :
    (orbit n d).image (mersenneInverse n) = orbit n (mersenneInverse n d) := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨x, hx, rfl⟩
    exact mersenne_inverse_mem_of_mem hn hd hx
  · intro he
    have hi := mersenne_inverse_coprime hd
    have hback := mersenne_inverse_mem_of_mem hn hi he
    rw [mersenne_inverse_involution hdlt hd] at hback
    have hecop := orbit_member_coprime (by omega : 0 < n) hi he
    exact Finset.mem_image.mpr ⟨mersenneInverse n e, hback,
      mersenne_inverse_involution (mersenne_orbit_member_lt hn he) hecop⟩

theorem mersenne_inverse_orbit_eq_iff {n d e : ℕ} (hn : 2 ≤ n)
    (hdlt : d < 2 ^ n - 1) (hd : Nat.gcd d (2 ^ n - 1) = 1)
    (helt : e < 2 ^ n - 1) (he : Nat.gcd e (2 ^ n - 1) = 1) :
    orbit n (mersenneInverse n d) = orbit n (mersenneInverse n e) ↔ orbit n d = orbit n e := by
  constructor
  · intro hi
    have hh := congrArg (fun u : Finset ℕ => u.image (mersenneInverse n)) hi
    change (orbit n (mersenneInverse n d)).image (mersenneInverse n) =
      (orbit n (mersenneInverse n e)).image (mersenneInverse n) at hh
    rw [mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn d) (mersenne_inverse_coprime hd),
      mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn e) (mersenne_inverse_coprime he),
      mersenne_inverse_involution hdlt hd, mersenne_inverse_involution helt he] at hh
    exact hh
  · intro h
    rw [← mersenne_inverse_image_orbit hn hdlt hd, ← mersenne_inverse_image_orbit hn helt he, h]

theorem mersenne_inverse_of_inverse_exponent {n : ℕ} (hn : 2 ≤ n) :
    mersenneInverse n (2 ^ n - 2) = 2 ^ n - 2 := by
  have hq : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  apply mersenne_inverse_eq_of_modEq (by omega)
  have hprod : (2 ^ n - 2) * (2 ^ n - 2) = (2 ^ n - 3) * (2 ^ n - 1) + 1 := by
    have ha : 2 ^ n - 3 + 1 = 2 ^ n - 2 := by omega
    have hb : 2 ^ n - 3 + 2 = 2 ^ n - 1 := by omega
    rw [← ha, ← hb]
    ring
  rw [hprod]
  simp only [Nat.ModEq, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
    Nat.zero_mod, zero_add, Nat.mod_mod]

end

section

open OMA.S_oeis_a401119

theorem inverse_orbit_member_lower {n e : ℕ} (hn : 2 ≤ n)
    (he : e ∈ orbit n (2 ^ n - 2)) :
    2 ^ (n - 1) - 1 ≤ e := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
  have hkn : k < n := Finset.mem_range.mp hk
  have hplt : 2 ^ k < 2 ^ n - 1 := power_lt_modulus hn hkn
  have hppos : 0 < 2 ^ k := pow_pos (by decide : 0 < 2) k
  have hqpos : 0 < 2 ^ n := pow_pos (by decide : 0 < 2) n
  have hdecomp : 2 ^ k * (2 ^ n - 2) =
      (2 ^ k - 1) * (2 ^ n - 1) + (2 ^ n - 1 - 2 ^ k) := by
    have hp : 2 ^ k - 1 + 1 = 2 ^ k := by omega
    have hq : 2 ^ n - 2 + 1 = 2 ^ n - 1 := by omega
    have ht : 2 ^ n - 1 - 2 ^ k + 2 ^ k = 2 ^ n - 1 := by omega
    nlinarith
  have hmod : (2 ^ k * (2 ^ n - 2)) % (2 ^ n - 1) =
      2 ^ n - 1 - 2 ^ k := by
    rw [hdecomp]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.mul_zero,
      Nat.zero_mod, zero_add, Nat.mod_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  have hple : 2 ^ k ≤ 2 ^ (n - 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hdouble : 2 ^ n = 2 ^ (n - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  omega



end

end MathFleet.W23.A401119
