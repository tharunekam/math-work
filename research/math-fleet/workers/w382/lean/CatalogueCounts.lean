import CatalogueCNF

namespace Erdos142Interval90.CatalogueCNF

open FourTermInterval FourTermInterval.Extrema

private theorem count_mono_inside (f g : Nat → Bool) (a n : Nat)
    (sub : ∀ i, a ≤ i → i < a+n → f i = true → g i = true) :
    count f a n ≤ count g a n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have tail := ih (a+1) (fun i lo hi => sub i (by omega) (by omega))
    cases hf : f a
    · cases hg : g a <;> simp [count,hf,hg] <;> omega
    · have hg := sub a (by omega) (by omega) hf
      simp only [count,hf,hg,if_true]
      omega

theorem equal_mask_of_inclusion (f g : Nat → Bool) (a n : Nat)
    (sub : ∀ i, a ≤ i → i < a+n → f i = true → g i = true)
    (counts : count f a n = count g a n) : mask f a n = mask g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have range : ∀ i, a+1 ≤ i → i < a+1+n → f i = true → g i = true :=
      fun i lo hi => sub i (by omega) (by omega)
    have mono := count_mono_inside f g (a+1) n range
    have head : f a = g a := by
      cases h : f a
      · cases k : g a
        · rfl
        · simp only [count,h,k,if_true,Bool.false_eq_true,if_false] at counts
          omega
      · exact (sub a (by omega) (by omega) h).symm
    have same : count f (a+1) n = count g (a+1) n := by
      simpa only [count,head,Nat.add_right_inj] using counts
    simp only [mask,head,ih (a+1) range same]

theorem equal_mask_of_contains {s : Nat → Bool} {n m : Nat} (included : Contains s n m)
    (size : count m.testBit 0 n = count s 0 n) : mask s 0 n = mask m.testBit 0 n :=
  (equal_mask_of_inclusion m.testBit s 0 n (fun j _ hj => included j (by omega)) size).symm

#print axioms equal_mask_of_contains

end Erdos142Interval90.CatalogueCNF
