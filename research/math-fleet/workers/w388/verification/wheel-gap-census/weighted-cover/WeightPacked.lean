prelude
import WeightedCapacity
import Init.Data.Nat.Div.Lemmas

namespace WheelWeightedCover

/-- The suffix of the histogram interpreted in base B. -/
def packAt (B p k : Nat) : Points → Nat
  | [] => 0
  | (i,w)::xs =>
      (if k ≤ i%p then w * B^(i%p-k) else 0) + packAt B p k xs

private theorem split_contribution (B e k w : Nat) :
    (if k ≤ e then w * B^(e-k) else 0) =
      (if e=k then w else 0) + B * (if k+1 ≤ e then w*B^(e-(k+1)) else 0) := by
  by_cases below : e < k
  · simp [show ¬k≤e by omega, show e≠k by omega, show ¬k+1≤e by omega]
  by_cases same : e = k
  · simp [same, show ¬k+1≤k by omega]
  have above : k+1 ≤ e := by omega
  have exponent : e-k = (e-(k+1))+1 := by omega
  simp only [if_pos above, if_pos (show k ≤ e by omega), if_neg same, Nat.zero_add,
    exponent, Nat.pow_succ]
  simp only [Nat.mul_comm,Nat.mul_left_comm]

private theorem pack_step (B p k : Nat) (xs : Points) :
    packAt B p k xs = classMass p k xs + B*packAt B p (k+1) xs := by
  induction xs with
  | nil => simp [packAt,classMass]
  | cons z xs ih =>
    rcases z with ⟨i,w⟩
    simp only [packAt,classMass,split_contribution B (i%p) k w,ih,Nat.mul_add]
    omega

private theorem class_le_mass (p r : Nat) (xs : Points) : classMass p r xs ≤ mass xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z xs ih =>
    rcases z with ⟨i,w⟩
    simp only [classMass, mass]
    split <;> omega

def digitsOK (B cap : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, packed => decide (packed%B ≤ cap) && digitsOK B cap n (packed/B)

private theorem class_le_of_digits {B p cap : Nat} (xs : Points) (small : mass xs < B)
    (steps start : Nat) (good : digitsOK B cap steps (packAt B p start xs)) :
    ∀ r, r < steps → classMass p (start+r) xs ≤ cap := by
  induction steps generalizing start with
  | zero => intro r hr; omega
  | succ n ih =>
    have sz : classMass p start xs < B := Nat.lt_of_le_of_lt (class_le_mass p start xs) small
    have positive : 0 < B := by omega
    simp only [digitsOK,Bool.and_eq_true,decide_eq_true_eq] at good
    have head := good.1
    have tail := good.2
    rw [pack_step, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt sz] at head
    rw [pack_step, Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt sz,Nat.zero_add] at tail
    intro r hr
    cases r with
    | zero => simpa using head
    | succ r =>
      have next := ih (start+1) tail r (by omega)
      simpa only [Nat.succ_add,Nat.add_succ] using next

/-- A base larger than the total weight makes every histogram digit exact.
    The closed certificate needs one numeric evaluation per input point and prime. -/
theorem commonBound_of_packed (xs : Points) (p cap B packed : Nat)
    (positive : 0 < p) (small : mass xs < B) (computed : packAt B p 0 xs = packed)
    (good : digitsOK B cap p packed) : commonBound xs (p,cap) := by
  simp only [commonBound,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨positive, ?_⟩
  intro r hr
  rw [←computed] at good
  simpa only [Nat.zero_add] using class_le_of_digits xs small p 0 good r (List.mem_range.mp hr)

#print axioms commonBound_of_packed

end WheelWeightedCover
