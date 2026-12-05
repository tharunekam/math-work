import RankData

namespace FourTermInterval.Rank15

def affinePoints (start step width : Nat) : List Nat :=
  (List.range' 0 width).map fun i => start+i*step

def padded (t : Nat → Bool) (start step width i : Nat) : Bool :=
  decide (i < width) && t (start+i*step)

private theorem count_range (s : Nat → Bool) (i n : Nat) :
    (List.range' i n).countP s = count s i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [List.range'_succ, List.countP_cons, count, ih, Nat.add_comm]

/-- Pull back along an affine sequence, selecting nothing beyond its final index. -/
theorem paddedFree {s t : Nat → Bool} {n a d w : Nat} (hf : Free s n)
    (hd : 0 < d) (inside : ∀ i, i < w → a+i*d < n)
    (sub : ∀ i, i < w → t (a+i*d) = true → s (a+i*d) = true) :
    Free (padded t a d w) 15 := by
  intro x g hg _ h0 h1 h2 h3
  simp only [padded, Bool.and_eq_true, decide_eq_true_eq] at h0 h1 h2 h3
  have e := inside _ h3.1
  have s1 := sub _ h1.1 h1.2
  have s2 := sub _ h2.1 h2.2
  have s3 := sub _ h3.1 h3.2
  simp only [Nat.add_mul, Nat.mul_assoc] at e s1 s2 s3
  exact hf (a+x*d) (g*d) (Nat.mul_pos hg hd) (by simpa only [Nat.add_assoc] using e)
    (sub _ h0.1 h0.2) (by simpa only [Nat.add_assoc] using s1)
    (by simpa only [Nat.add_assoc] using s2) (by simpa only [Nat.add_assoc] using s3)

theorem listCount_le_padded (t : Nat → Bool) (a d : Nat) {w : Nat} (hw : w ≤ 15) :
    (affinePoints a d w).countP t ≤ count (padded t a d w) 0 15 := by
  rw [← count_range]
  have eq : (affinePoints a d w).countP t = (List.range' 0 w).countP (padded t a d w) := by
    rw [affinePoints, List.countP_map]
    apply List.countP_congr
    intro k hk
    have hkw : k < w := by simpa using hk
    simp [padded, hkw]
  rw [eq]
  exact (List.range'_sublist_right.mpr hw).countP_le

/-- Bind a checked rank lookup to an affine chunk, including truncated chunks and
a future selection that is only a subset of the original free set. -/
theorem affine_of_upper {s t : Nat → Bool} {n a d w m : Nat}
    (upper : ∀ {f : Nat → Bool}, Free f 15 → MaskRank.Covered f 15 m → count f 0 15 ≤ rank m)
    (hf : Free s n) (hd : 0 < d) (hw : w ≤ 15) (inside : ∀ i, i < w → a+i*d < n)
    (sub : ∀ i, i < w → t (a+i*d) = true → s (a+i*d) = true)
    (packed : ∀ i, i < w → t (a+i*d) = true → m.testBit i = true) :
    (affinePoints a d w).countP t ≤ rank m := by
  apply Nat.le_trans (listCount_le_padded t a d hw)
  apply upper (paddedFree hf hd inside sub)
  intro i _ selected
  simp only [padded, Bool.and_eq_true, decide_eq_true_eq] at selected
  exact packed i selected.1 selected.2

/-- Pack an affine chunk in increasing-index order, with its first position as bit zero. -/
def extract (available : Nat → Bool) (start step : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if available start then 1 else 0) + 2*extract available (start+step) step n

theorem extract_bit (available : Nat → Bool) (a d w i : Nat) (hi : i < w) :
    (extract available a d w).testBit i = available (a+i*d) := by
  induction w generalizing a i with
  | zero => omega
  | succ w ih =>
    cases i with
    | zero =>
      cases ha : available a <;> simp [extract, ha, Nat.testBit_eq_decide_div_mod_eq]
    | succ i =>
      rw [extract, Nat.testBit_succ]
      have half : ((if available a then 1 else 0) + 2*extract available (a+d) d w)/2 =
          extract available (a+d) d w := by split <;> omega
      rw [half, ih (a+d) i (by omega), Nat.succ_mul]
      congr 1
      omega

theorem extract_lt (available : Nat → Bool) (a d w : Nat) :
    extract available a d w < 2^w := by
  induction w generalizing a with
  | zero => simp [extract]
  | succ w ih =>
    have h := ih (a+d)
    rw [extract, Nat.pow_succ]
    split <;> omega

#print axioms affine_of_upper
#print axioms extract_bit
end FourTermInterval.Rank15
