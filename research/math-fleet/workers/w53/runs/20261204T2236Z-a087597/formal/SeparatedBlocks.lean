import CanonicalDigitRun

namespace A087597.SeparatedBlocks

open OMA.S_oeis_a087597 A087597.DigitRun

/-- Append specified decimal digits from most significant to least significant. -/
def writeSuffix (p : ℕ) : List (Fin 10) → ℕ
  | [] => p
  | d :: ds => writeSuffix (d.val + 10*p) ds

theorem writeSuffix_value (p : ℕ) (ds : List (Fin 10)) :
    writeSuffix p ds = 10^ds.length * p + writeSuffix 0 ds := by
  induction ds generalizing p with
  | nil => simp [writeSuffix]
  | cons d ds ih =>
    change writeSuffix (d.val + 10*p) ds =
      10^(ds.length+1)*p + writeSuffix (d.val + 10*0) ds
    rw [ih (d.val + 10*p), ih (d.val+10*0), pow_succ]
    ring

/-- The two prefixes have the same final digit. Any shared suffix therefore
    transports their difference contribution by its exact positional weight. -/
theorem transport (ds : List (Fin 10)) (p q gain : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hlast : p%10 = q%10)
    (hdiff : a040115 p = a040115 q + gain) :
    a040115 (writeSuffix p ds) =
      a040115 (writeSuffix q ds) + 10^ds.length * gain := by
  induction ds generalizing p q gain with
  | nil => simpa only [writeSuffix, List.length_nil, pow_zero, one_mul] using hdiff
  | cons d ds ih =>
    have hd : d.val < 10 := d.isLt
    have hp' : 0 < d.val+10*p := by omega
    have hq' : 0 < d.val+10*q := by omega
    have same : (d.val+10*p)%10 = (d.val+10*q)%10 := by omega
    have difference : a040115 (d.val+10*p) =
        a040115 (d.val+10*q) + 10*gain := by
      rw [append_digit hp hd, append_digit hq hd, hlast, hdiff]
      ring
    change a040115 (writeSuffix (d.val+10*p) ds) =
      a040115 (writeSuffix (d.val+10*q) ds) + 10^(ds.length+1)*gain
    rw [ih _ _ _ hp' hq' same difference, pow_succ]
    ring

/-- For p followed by g+1 zeros and a nonzero-headed decimal block h::ds,
    compute D using the high digit boundary, the lower block and the gap. -/
theorem separated (p g : ℕ) (h : Fin 10) (ds : List (Fin 10))
    (hp : 0 < p) (hh : 0 < h.val) :
    a040115 (writeSuffix (h.val + 10*appendRun p 0 (g+1)) ds) =
      a040115 (writeSuffix h.val ds) + 10^ds.length *
        (h.val + 10*(10^g*(p%10 + 10*a040115 p))) := by
  let z := appendRun p 0 (g+1)
  have hz : 0 < z := appendRun_pos 0 (g+1) hp
  have hzm : z%10 = 0 := appendRun_mod p 0 g (by decide)
  have hzd : a040115 z = 10^g*(p%10+10*a040115 p) := by
    have hzeroJump (j : ℕ) : jump 0 j = j := by
      change Int.natAbs ((0 : ℤ) - (j : ℤ)) = j
      rw [zero_sub, Int.natAbs_neg] <;> rfl
    change a040115 (appendRun p 0 (g+1)) = _
    rw [appendRun_shift g hp (by decide), hzeroJump]
  have hd : h.val < 10 := h.isLt
  have hzero : a040115 h.val = 0 := by
    unfold a040115
    rw [Nat.digits_of_lt 10 h.val (by omega) hd] <;> rfl
  apply transport ds (h.val+10*z) h.val _ (by omega) hh (by omega)
  rw [append_digit hz hd, hzm, hzd, hzero, zero_add]
  simp [jump]

end A087597.SeparatedBlocks

#print axioms A087597.SeparatedBlocks.writeSuffix_value
#print axioms A087597.SeparatedBlocks.transport
#print axioms A087597.SeparatedBlocks.separated
