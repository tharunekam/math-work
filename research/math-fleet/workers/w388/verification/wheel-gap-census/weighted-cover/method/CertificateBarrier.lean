prelude
import WeightedCapacity

namespace WheelWeightedCover

private def massBelow (p t : Nat) : Points → Nat
  | [] => 0
  | (i,w)::xs => (if i%p<t then w else 0) + massBelow p t xs

private theorem below_zero (p : Nat) (xs : Points) : massBelow p 0 xs = 0 := by
  induction xs with
  | nil => rfl
  | cons z xs ih => cases z; simp [massBelow,ih]

private theorem below_all {p : Nat} (positive : 0 < p) (xs : Points) :
    massBelow p p xs = mass xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rcases z with ⟨i,w⟩
    simp [massBelow,mass,Nat.mod_lt i positive,ih]

private theorem below_next (p t : Nat) (xs : Points) :
    massBelow p (t+1) xs = massBelow p t xs + classMass p t xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rcases z with ⟨i,w⟩
    simp only [massBelow,classMass,ih]
    by_cases low : i%p < t
    · rw [if_pos (show i%p < t+1 by omega), if_pos low, if_neg (show i%p ≠ t by omega)]
      omega
    · by_cases eq : i%p = t
      · rw [if_pos (show i%p < t+1 by omega), if_neg low, if_pos eq]
        omega
      · rw [if_neg (show ¬ i%p < t+1 by omega), if_neg low, if_neg eq]
        omega

/-- A uniform upper bound for all p classes carries at most p times that
    upper bound in total point weight. -/
theorem mass_le_prime_times_cap (xs : Points) (p b : Nat) (cap : commonBound xs (p,b)) :
    mass xs ≤ p*b := by
  simp only [commonBound, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at cap
  have bounded (t : Nat) (ht : t ≤ p) : massBelow p t xs ≤ t*b := by
    induction t with
    | zero => simp [below_zero]
    | succ t ih =>
      have tail := ih (by omega)
      have one : classMass p t xs ≤ b := cap.2 t (List.mem_range.mpr (by omega))
      rw [below_next,Nat.succ_mul]
      omega
  simpa only [below_all cap.1] using bounded p (Nat.le_refl _)

def reciprocalUnits (u : Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (p,_)::xs => u p + reciprocalUnits u xs

private theorem total_units (D : Nat) (u : Nat → Nat) (xs : Points) (bounds : List (Nat × Nat))
    (caps : ∀ z ∈ bounds, commonBound xs z)
    (scaled : ∀ z ∈ bounds, z.1*u z.1 = D) :
    mass xs * reciprocalUnits u bounds ≤ D*sumBounds bounds := by
  induction bounds with
  | nil => simp [reciprocalUnits,sumBounds]
  | cons z bs ih =>
    rcases z with ⟨p,b⟩
    have scale : p*u p = D := scaled (p,b) (by simp)
    have one : mass xs * u p ≤ D*b := calc
      mass xs * u p ≤ (p*b)*u p :=
        Nat.mul_le_mul_right _ (mass_le_prime_times_cap xs p b (caps (p,b) (by simp)))
      _ = (p*u p)*b := Nat.mul_right_comm p b (u p)
      _ = D*b := by rw [scale]
    have tail := ih (fun z hz => caps z (by simp [hz])) (fun z hz => scaled z (by simp [hz]))
    simp only [reciprocalUnits,sumBounds,Nat.mul_add]
    omega

/-- After clearing a common denominator D, strict weighted capacity forces
    the sum of the reciprocals of the still-free primes below one. -/
theorem strict_capacity_forces_reciprocal_budget (D : Nat) (positive : 0 < D)
    (u : Nat → Nat) (xs : Points) (fixed bounds : List (Nat × Nat))
    (validWeights : valid xs fixed bounds) (scaled : ∀ z ∈ bounds, z.1*u z.1 = D) :
    reciprocalUnits u bounds < D := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at validWeights
  obtain ⟨⟨⟨_,_⟩,caps⟩,strict⟩ := validWeights
  have lower := total_units D u xs bounds caps scaled
  have top := Nat.mul_lt_mul_of_pos_left strict positive
  have h := Nat.lt_of_le_of_lt lower top
  rw [Nat.mul_comm D (mass xs)] at h
  exact Nat.lt_of_mul_lt_mul_left h

#print axioms mass_le_prime_times_cap
#print axioms strict_capacity_forces_reciprocal_budget

end WheelWeightedCover
