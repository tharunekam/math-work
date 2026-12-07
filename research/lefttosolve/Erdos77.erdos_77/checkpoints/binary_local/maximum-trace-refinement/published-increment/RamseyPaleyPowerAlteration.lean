import RamseyPaleyBlockAlteration
import Mathlib.Tactic.Ring

namespace Erdos77ProductAlteration

/-- Without-replacement sampling is bounded by the with-replacement
power ratio. All factors are natural numbers, including the denominators. -/
theorem sample_containment_power {h n t : ℕ} (th : t ≤ h) (hn : h ≤ n) :
    (n-t).choose (h-t) * n^t ≤ n.choose h * h^t := by
  have fall (d : ℕ) : h.descFactorial d * n^d ≤ n.descFactorial d * h^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      have step : (h-d)*n ≤ (n-d)*h := by
        rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm h n]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left d hn) _
      calc
        _ = ((h-d)*n) * (h.descFactorial d*n^d) := by rw [Nat.descFactorial_succ, pow_succ]; ring
        _ ≤ ((n-d)*h) * (n.descFactorial d*h^d) := Nat.mul_le_mul step ih
        _ = _ := by rw [Nat.descFactorial_succ, pow_succ]; ring
  have chooseRatio : h.choose t*n^t ≤ n.choose t*h^t := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos t)
    simpa only [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_assoc] using fall t
  have identity : n.choose t * (n-t).choose (h-t) = n.choose h * h.choose t :=
    (Nat.choose_mul (n := n) (k := h) th).symm
  have both : n.choose t * ((n-t).choose (h-t) * n^t) ≤ n.choose t * (n.choose h*h^t) := by
    calc
      _ = (n.choose t * (n-t).choose (h-t))*n^t := by ring
      _ = n.choose h * (h.choose t*n^t) := by rw [identity]; ring
      _ ≤ n.choose h * (n.choose t*h^t) := Nat.mul_le_mul_left _ chooseRatio
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left both (Nat.choose_pos (th.trans hn))

/-- A division-free first-moment criterion using only powers, block count
and block size. Neither independence of the blocks nor a graph is assumed. -/
theorem exists_block_packing_of_power {α : Type*} [DecidableEq α]
    (V : Finset α) (blocks : Finset (Finset α)) {b s h m : ℕ}
    (inside : ∀ B ∈ blocks, B ⊆ V ∧ B.card ≤ b)
    (sh : s+1 ≤ h) (hn : h ≤ V.card) (mh : m ≤ h)
    (small : blocks.card*(b*h)^(s+1) < (h-m+1)*V.card^(s+1)) :
    ∃ S ⊆ V, m ≤ S.card ∧ ∀ B ∈ blocks, (S ∩ B).card ≤ s := by
  apply exists_block_packing_of_sample V blocks inside sh mh
  let t := s+1
  have ratio := sample_containment_power (n := V.card) sh hn
  have cpos : 0 < V.card.choose h := Nat.choose_pos hn
  change blocks.card*b.choose t*(V.card-t).choose (h-t) < V.card.choose h*(h-m+1)
  suffices scaled : (blocks.card*b.choose t*(V.card-t).choose (h-t))*V.card^t <
      (V.card.choose h*(h-m+1))*V.card^t by
    by_contra! rev
    exact scaled.not_ge (Nat.mul_le_mul_right _ rev)
  calc
    _ = (blocks.card*b.choose t)*((V.card-t).choose (h-t)*V.card^t) := by ring
    _ ≤ (blocks.card*b^t)*(V.card.choose h*h^t) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.choose_le_pow b t)) ratio
    _ = V.card.choose h * (blocks.card*(b*h)^t) := by rw [mul_pow]; ring
    _ < V.card.choose h * ((h-m+1)*V.card^t) := Nat.mul_lt_mul_of_pos_left small cpos
    _ = _ := by ring

end Erdos77ProductAlteration

#print axioms Erdos77ProductAlteration.sample_containment_power
#print axioms Erdos77ProductAlteration.exists_block_packing_of_power
