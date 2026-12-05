import NearPrefix
import WindowBound90

namespace FourTermInterval.NeighborPacking

private theorem count_congr (s t : Nat → Bool) (i width : Nat)
    (agree : ∀ j < width, s (i+j) = t (i+j)) : count s i width = count t i width := by
  induction width generalizing i with
  | zero => rfl
  | succ n ih =>
    have first := agree 0 (by omega)
    have tail := ih (i+1) (by
      intro j hj
      have a := agree (1+j) (by omega)
      simpa only [Nat.add_assoc] using a)
    simp only [count,Nat.add_zero] at first ⊢
    rw [first,tail]

theorem known_prefix_bits {s : Nat → Bool} {n code : Nat}
    (eqn : Extrema.mask s 0 n = code) (j : Nat) (hj : j < n) :
    s j = code.testBit j := by
  have e := Extrema.mask_testBit s 0 n j hj
  rw [eqn] at e
  simpa only [Nat.zero_add] using e.symm

theorem known_prefix_count {s : Nat → Bool} {n code : Nat} (eqn : Extrema.mask s 0 n = code) :
    count s 0 n = count code.testBit 0 n :=
  count_congr s code.testBit 0 n (fun j hj => by simpa only [Nat.zero_add] using known_prefix_bits eqn j hj)

theorem known_prefix_yes {s : Nat → Bool} {n code : Nat} {yes : List Nat}
    (eqn : Extrema.mask s 0 n = code)
    (checked : yes.all (fun j => decide (j<n) && code.testBit j) = true) :
    ∀ j ∈ yes, s j = true := by
  intro j hj
  have hb := List.all_eq_true.mp checked j hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact (known_prefix_bits eqn j hb.1).trans hb.2

#print axioms known_prefix_count
end FourTermInterval.NeighborPacking
