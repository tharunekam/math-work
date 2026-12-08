import MultiSectorCoefficientEnvelope

namespace MultiSectorCoefficientSign

open MultiSectorCoefficientEnvelope

private theorem power_pos {A : Nat} (ha : 0 < A) (xs : List Nat) : 0 < powerProduct A xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons i xs ih => exact Nat.mul_pos (Nat.pow_pos ha) ih

/-- Retain the plus factor at the marked exponent; all other normalized
factors are at least one. -/
private theorem marked_lower (A m : Nat) (xs : List Nat) (hm : m ∈ xs) :
    (A^m + 1) * powerProduct A xs ≤ A^m * plusProduct A xs := by
  induction xs with
  | nil => simp at hm
  | cons i xs ih =>
    change (A^m+1)*(A^i*powerProduct A xs) ≤ A^m*((A^i+1)*plusProduct A xs)
    obtain heq | hrest := List.mem_cons.mp hm
    · subst i
      rw [Nat.mul_left_comm (A^m+1) (A^m)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (lower A xs))
    · calc
        _ = A^i*((A^m+1)*powerProduct A xs) := by ac_rfl
        _ ≤ (A^i+1)*(A^m*plusProduct A xs) := Nat.mul_le_mul (Nat.le_succ _) (ih hrest)
        _ = _ := by ac_rfl

/-- The contribution of *one* exponent below the entire opposing list
strictly dominates that opposing list. There is no cardinality bound. -/
theorem dominant {A m : Nat} (hA : 4 ≤ A) (ps ns : List Nat)
    (hm : m ∈ ps) (hn : ns.Nodup) (ht : ∀ i ∈ ns, m < i) :
    powerProduct A ps * plusProduct A ns < plusProduct A ps * powerProduct A ns := by
  have nt := tail_envelope (by omega : 3 ≤ A) m ns hn ht
  have H := marked_lower A m ps hm
  have hpow := power_pos (by omega : 0 < A) ns
  have hs : (A-2)*A^m+1 < (A-2)*(A^m+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have bound : A^m * plusProduct A ns < (A^m+1) * powerProduct A ns := by
    apply Nat.lt_of_mul_lt_mul_left (a := A-2)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt nt (Nat.mul_lt_mul_of_pos_right hs hpow)
  apply Nat.lt_of_mul_lt_mul_left (a := A^m)
  calc
    A^m*(powerProduct A ps*plusProduct A ns) = powerProduct A ps*(A^m*plusProduct A ns) := by ac_rfl
    _ < powerProduct A ps*((A^m+1)*powerProduct A ns) :=
      Nat.mul_lt_mul_of_pos_left bound (power_pos (by omega) ps)
    _ = ((A^m+1)*powerProduct A ps)*powerProduct A ns := by ac_rfl
    _ ≤ (A^m*plusProduct A ps)*powerProduct A ns := Nat.mul_le_mul_right _ H
    _ = A^m*(plusProduct A ps*powerProduct A ns) := by ac_rfl

/-- Reversing the sides reverses the strictly dominant normalized ratio. -/
theorem dominant_reverse {A m : Nat} (hA : 4 ≤ A) (ps ns : List Nat)
    (hm : m ∈ ns) (hp : ps.Nodup) (ht : ∀ i ∈ ps, m < i) :
    plusProduct A ps * powerProduct A ns < powerProduct A ps * plusProduct A ns := by
  simpa only [Nat.mul_comm] using dominant hA ns ps hm hp ht

/-- Compare an actual coefficient F to its leading monomial L from their
exact cross-product identities. -/
theorem coefficient_gt {A m F L : Nat} (hA : 4 ≤ A) (ps ns : List Nat)
    (hm : m ∈ ps) (hn : ns.Nodup) (ht : ∀ i ∈ ns, m < i)
    (hF : F * plusProduct A ns = plusProduct A ps)
    (hL : L * powerProduct A ns = powerProduct A ps) : L < F := by
  have hh := dominant hA ps ns hm hn ht
  rw [← hF, ← hL, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (powerProduct A ns)] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

theorem coefficient_lt {A m F L : Nat} (hA : 4 ≤ A) (ps ns : List Nat)
    (hm : m ∈ ns) (hp : ps.Nodup) (ht : ∀ i ∈ ps, m < i)
    (hF : F * plusProduct A ns = plusProduct A ps)
    (hL : L * powerProduct A ns = powerProduct A ps) : F < L := by
  have hh := dominant_reverse hA ps ns hm hp ht
  rw [← hF, ← hL, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm (powerProduct A ns)] at hh
  exact Nat.lt_of_mul_lt_mul_right hh

end MultiSectorCoefficientSign
