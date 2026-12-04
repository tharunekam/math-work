module

public import WheelCover

/-! A periodic sieve for blocks below the uniform 10¹³ threshold. Each row keeps
only the shifts whose divisor-pairing bound holds at the left endpoint. -/

@[expose] public section

namespace W49.SizeAwareWheelCover

open W49.WheelCover (rowBits tile shifts)

private theorem rowBits_sound {p inv i : ℕ} (ks : List ℕ)
    (hit : (rowBits p inv ks).testBit i = true) :
    ∃ k ∈ ks, 360360*i ≡ k [MOD p] := by
  induction ks with
  | nil => simp [rowBits] at hit
  | cons k ks ih =>
    simp only [rowBits, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with head | tail
    · by_cases eq : 360360 * (k * inv % p) % p = k % p
      · rw [if_pos eq, Nat.testBit_two_pow] at head
        have ind : k * inv % p = i := of_decide_eq_true head
        refine ⟨k, List.mem_cons_self, ?_⟩
        change (360360 * i) % p = k % p
        rw [← ind]
        exact eq
      · rw [if_neg eq] at head
        simp at head
    · obtain ⟨d, hd, hm⟩ := ih tail
      exact ⟨d, List.mem_cons_of_mem _ hd, hm⟩

private theorem tile_sound {p base : ℕ} (h : ℕ) {i : ℕ}
    (hit : (tile p base h).testBit i = true) :
    ∃ r, base.testBit r = true ∧ i ≡ r [MOD p] := by
  induction h generalizing i with
  | zero => exact ⟨i, hit, rfl⟩
  | succ h ih =>
    simp only [tile, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with left | ⟨le, right⟩
    · exact ih left
    · obtain ⟨r, hr, hc⟩ := ih right
      refine ⟨r, hr, ?_⟩
      have add : i - p*2^h + p*2^h = i := Nat.sub_add_cancel le
      calc
        i % p = (i - p * 2^h + p * 2^h) % p := congrArg (· % p) add.symm
        _ = (i - p * 2^h) % p := Nat.add_mul_mod_self_left _ _ _
        _ = r % p := hc

/-- Each retained shift permits complementary divisor pairing throughout the block. -/
def safeShifts (start p : ℕ) : List ℕ :=
  shifts.filter (fun k => decide ((k*p)^2+k < 360360*start))

def primeMask (start width : ℕ) (rule : ℕ × ℕ) : ℕ :=
  let p := rule.1
  if p.Prime ∧ Nat.Coprime 360360 p then
    tile p (rowBits p rule.2 (safeShifts start p)) ((width / p + 3).log2 + 1) >>> (start % p)
  else 0

private theorem primeMask_sound {start width i : ℕ} (rule : ℕ × ℕ)
    (hit : (primeMask start width rule).testBit i = true) :
    ¬ W49.FrontierWheelMath.Good (360360*(start+i)) := by
  obtain ⟨p, inv⟩ := rule
  by_cases ok : p.Prime ∧ Nat.Coprime 360360 p
  · simp only [primeMask, if_pos ok, Nat.testBit_shiftRight] at hit
    obtain ⟨r, row, same⟩ := tile_sound _ hit
    obtain ⟨k, hk, eq⟩ := rowBits_sound (safeShifts start p) row
    obtain ⟨hk, size⟩ : k ∈ shifts ∧ (k*p)^2+k < 360360*start := by
      simpa only [safeShifts, List.mem_filter, decide_eq_true_eq] using hk
    obtain ⟨div, margin⟩ := W49.FrontierWheelMath.thirteen_shift_margins k hk
    have positive : 0 < k := by
      simp only [shifts, List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    have base : start ≡ start % p [MOD p] := by simp [Nat.ModEq]
    have adv : start+i ≡ r [MOD p] := (base.add_right i).trans same
    exact W49.FrontierWheelMath.not_good_of_wheel_prime_residue (W := 360360) (t := start+i)
      positive (by omega) div ok.1 ok.2 ((adv.mul_left 360360).trans eq) (by omega) margin
  · simp [primeMask, ok] at hit

def unionMask (start width : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | rule :: rules => primeMask start width rule ||| unionMask start width rules

private theorem unionMask_sound {start width i : ℕ} (rules : List (ℕ × ℕ))
    (hit : (unionMask start width rules).testBit i = true) :
    ¬ W49.FrontierWheelMath.Good (360360*(start+i)) := by
  induction rules with
  | nil => simp [unionMask] at hit
  | cons rule rules ih =>
    simp only [unionMask, Nat.testBit_or, Bool.or_eq_true] at hit
    rcases hit with head | tail
    · exact primeMask_sound rule head
    · exact ih tail

/-- An all-ones mask excludes every wheel multiple in the indicated block. -/
theorem covered {start width : ℕ} (rules : List (ℕ × ℕ))
    (mask : (unionMask start width rules) % 2^width = 2^width-1) :
    ∀ i < width, ¬ W49.FrontierWheelMath.Good (360360*(start+i)) := by
  intro i hi
  have bits := congrArg (fun x : ℕ => x.testBit i) mask
  have hit : (unionMask start width rules).testBit i = true := by
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
      Bool.true_and] using bits
  exact unionMask_sound rules hit

#print axioms W49.SizeAwareWheelCover.covered

end W49.SizeAwareWheelCover
