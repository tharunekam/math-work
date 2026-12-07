import Terminal

namespace Erdos470Work.ProfileBounds

open Erdos470Work.Terminal

/-- One ordered prime slot, paired with a lower bound and its actual exponent. -/
structure Slot where
  lower : ℕ
  actual : ℕ
  exponent : ℕ

def product (f : Slot → ℕ) : List Slot → ℕ
  | [] => 1
  | r::rest => f r * product f rest

def lowerValue (l : List Slot) : ℕ := product (fun r => r.lower ^ r.exponent) l
def actualValue (l : List Slot) : ℕ := product (fun r => r.actual ^ r.exponent) l
def lowerSigma (l : List Slot) : ℕ := product (fun r => geometric r.lower r.exponent) l
def actualSigma (l : List Slot) : ℕ := product (fun r => geometric r.actual r.exponent) l

theorem profile_bounds (l : List Slot) (ordered : ∀ r ∈ l, r.lower ≤ r.actual) :
    lowerValue l ≤ actualValue l ∧
    actualSigma l * lowerValue l ≤ lowerSigma l * actualValue l := by
  induction l with
  | nil => simp [lowerValue,actualValue,lowerSigma,actualSigma,product]
  | cons r rest ih =>
    have hr := ordered r (by simp)
    have hrest : ∀ t ∈ rest, t.lower ≤ t.actual :=
      fun t ht => ordered t (List.mem_cons_of_mem _ ht)
    obtain ⟨hn,hs⟩ := ih hrest
    constructor
    · change r.lower^r.exponent * lowerValue rest ≤ r.actual^r.exponent * actualValue rest
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hr _) hn
    · change (geometric r.actual r.exponent * actualSigma rest) *
           (r.lower^r.exponent * lowerValue rest) ≤
        (geometric r.lower r.exponent * lowerSigma rest) *
           (r.actual^r.exponent * actualValue rest)
      calc
        _ = (geometric r.actual r.exponent * r.lower^r.exponent) *
              (actualSigma rest * lowerValue rest) := by ring
        _ ≤ (geometric r.lower r.exponent * r.actual^r.exponent) *
              (lowerSigma rest * actualValue rest) :=
          Nat.mul_le_mul (cross_ratio hr _) hs
        _ = _ := by ring

theorem abundance_cap (l : List Slot) (ordered : ∀ r ∈ l, r.lower ≤ r.actual)
    (positive : 0<lowerValue l) (cap : lowerSigma l ≤ 2*lowerValue l) :
    actualSigma l ≤ 2*actualValue l := by
  apply Nat.le_of_mul_le_mul_left (c := lowerValue l) _ positive
  calc
    lowerValue l * actualSigma l = actualSigma l * lowerValue l := by ring
    _ ≤ lowerSigma l * actualValue l := (profile_bounds l ordered).2
    _ ≤ (2*lowerValue l) * actualValue l := Nat.mul_le_mul_right _ cap
    _ = lowerValue l * (2*actualValue l) := by ring

theorem size_cap {M : ℕ} (l : List Slot) (ordered : ∀ r ∈ l, r.lower ≤ r.actual)
    (cap : M ≤ lowerValue l) : M ≤ actualValue l :=
  cap.trans (profile_bounds l ordered).1

end Erdos470Work.ProfileBounds
