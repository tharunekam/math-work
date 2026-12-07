import NineStarBudget

namespace Erdos132.NineStarBudget

def sumFirst (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumFirst f n + f n

theorem sumFirst_mono (f : Nat → Nat) {a b : Nat} (ab : a ≤ b) :
    sumFirst f a ≤ sumFirst f b := by
  induction b with
  | zero =>
    have ha : a=0 := by omega
    simp [ha]
  | succ b ih =>
    by_cases before : a≤b
    · have prior := ih before
      change _ ≤ sumFirst f b + f b
      omega
    · have ha : a=b+1 := by omega
      simp [ha]

theorem four_terms_le_sum (f : Nat → Nat) {i j k l n : Nat}
    (ij : i<j) (jk : j<k) (kl : k<l) (last : l<n) :
    f i+f j+f k+f l ≤ sumFirst f n := by
  have p := sumFirst_mono f (Nat.succ_le_of_lt ij)
  have q := sumFirst_mono f (Nat.succ_le_of_lt jk)
  have r := sumFirst_mono f (Nat.succ_le_of_lt kl)
  have s := sumFirst_mono f (Nat.succ_le_of_lt last)
  simp only [sumFirst] at p q r s
  omega

def Test.thresholdOK (r : Test) (cutoff : Nat) : Bool :=
  let cost := fun i => weighted r.weights (r.star i)
  decide (weighted r.weights (fun q => r.room.getD q 0) +
    sumFirst (fun i => cutoff-cost i) r.profiles.length < 4*cutoff)

/-- The deficit of four distinct candidate scores is bounded by the total
deficit across the whole list. This certifies all selections in linear time. -/
theorem Test.threshold_excludes {r : Test} {cutoff : Nat}
    (valid : r.thresholdOK cutoff = true) {i j k l : Nat}
    (ij : i<j) (jk : j<k) (kl : k<l) (last : l<r.profiles.length) :
    ¬∀ q, r.star i q+r.star j q+r.star k q+r.star l q ≤ r.room.getD q 0 := by
  intro fits
  let cost := fun i => weighted r.weights (r.star i)
  let cap := weighted r.weights (fun q => r.room.getD q 0)
  have checked : cap+sumFirst (fun s => cutoff-cost s) r.profiles.length < 4*cutoff :=
    of_decide_eq_true valid
  have deficits := four_terms_le_sum (fun s => cutoff-cost s) ij jk kl last
  have upper : cost i+cost j+cost k+cost l ≤ cap := by
    have h := weighted_mono r.weights fits
    rw [weighted_four] at h
    exact h
  omega

end Erdos132.NineStarBudget
#print axioms Erdos132.NineStarBudget.four_terms_le_sum
#print axioms Erdos132.NineStarBudget.Test.threshold_excludes
