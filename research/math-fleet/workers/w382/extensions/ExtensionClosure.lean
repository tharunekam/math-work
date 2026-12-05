import ExtensionSub

namespace Erdos142Interval90.ExtensionClosure
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.CatalogueCNF

def maximal24 (s : Nat → Bool) : Prop :=
  count s 0 45 ≤ 23 ∨ mask s 0 45 = 31804531573431 ∨ mask s 0 45 = 32608170874599

theorem class_of_upper {s : Nat → Bool} {m upper packed : Nat} (free : Free s 45)
    (contains : Contains s 45 m) (check : verifies m upper packed = true)
    (shape : count upper.testBit 0 45 ≤ 23 ∨
      (count upper.testBit 0 45 = 24 ∧
        (mask upper.testBit 0 45 = 31804531573431 ∨ mask upper.testBit 0 45 = 32608170874599))) :
    maximal24 s := by
  have sub := subset_upper free contains check
  have mono {f g : Nat → Bool} (a n : Nat)
      (incl : ∀ i, a ≤ i → i < a+n → f i = true → g i = true) :
      count f a n ≤ count g a n := by
    induction n generalizing a with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      have tail := ih (a+1) (fun i lo hi => incl i (by omega) (by omega))
      cases hf : f a
      · cases hg : g a <;> simp [count,hf,hg] <;> omega
      · have hg := incl a (by omega) (by omega) hf
        simp only [count,hf,hg,if_true]
        omega
  have inc : ∀ i, 0 ≤ i → i < 0+45 → s i = true → upper.testBit i = true :=
    fun i _ hi => sub i hi
  have bound := mono 0 45 inc
  rcases shape with small | ⟨cap,options⟩
  · exact Or.inl (by omega)
  · by_cases low : count s 0 45 ≤ 23
    · exact Or.inl low
    · have same := equal_mask_of_inclusion s upper.testBit 0 45 inc (by omega)
      unfold maximal24
      rw [same]
      exact Or.inr options

#print axioms class_of_upper
end Erdos142Interval90.ExtensionClosure
