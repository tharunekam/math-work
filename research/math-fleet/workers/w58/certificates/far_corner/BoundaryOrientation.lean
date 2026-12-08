import Mathlib

/-! Finite boundary-square words and their orthogonal incidence budget. -/

namespace MathFleet.W58.BoundaryOrientation

open scoped BigOperators

/-- Zero, the two parallel pairs, and the four triple-edge words.
The first two positions meet at the chosen root of the square. -/
def mask (w : Fin 7) : ℕ := ![0, 5, 10, 7, 11, 13, 14] w

def bit (w : Fin 7) (j : ℕ) : Bool := (mask w).testBit j

def evenFour (p q r s : Bool) : Bool := (p != q) == (r != s)

def orth (w v : Fin 7) : Bool :=
  evenFour (bit w 0 && bit v 0) (bit w 1 && bit v 1)
    (bit w 2 && bit v 2) (bit w 3 && bit v 3)

/-- The derivative of one Boolean orientation around a geometric square. -/
theorem gradient_even (x y z t : Bool) :
    evenFour (x != y) (x != z) (z != t) (y != t) = true := by
  cases x <;> cases y <;> cases z <;> cases t <;> decide

/-- Five retained labels: a common center, two leaves at the first free
axis, and two further leaves at the second free axis. -/
def treeTest (a b c d e : Fin 7) : Bool :=
  bit a 0 && bit a 1 && bit b 0 && bit c 0 && bit d 1 && bit e 1 &&
    orth a b && orth a c && orth a d && orth a e &&
    orth b c && orth b d && orth b e && orth c d && orth c e && orth d e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem forbidden_five_words : ∀ a b c d e : Fin 7, treeTest a b c d e = false := by
  decide +kernel

section Incidence

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

def encode (v : ι → κ → ZMod 2) (w : ι → ZMod 2) (j : κ) : ZMod 2 :=
  ∑ i, w i * v i j

theorem decode (v : ι → κ → ZMod 2)
    (hv : ∀ i k, (∑ j, v i j * v k j) = if i = k then 1 else 0)
    (w : ι → ZMod 2) (k : ι) :
    (∑ j, encode v w j * v k j) = w k := by
  calc
    _ = ∑ i, ∑ j, w i * (v i j * v k j) := by
      simp only [encode, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = ∑ i, w i * (∑ j, v i j * v k j) := by
      simp only [Finset.mul_sum]
    _ = w k := by simp [hv]

theorem incidence_card (v : ι → κ → ZMod 2)
    (hv : ∀ i k, (∑ j, v i j * v k j) = if i = k then 1 else 0) :
    Fintype.card ι ≤ Fintype.card κ := by
  classical
  have inj : Function.Injective (encode v) := by
    intro p q hp
    funext k
    calc
      p k = ∑ j, encode v p j * v k j := (decode v hv p k).symm
      _ = ∑ j, encode v q j * v k j := by rw [hp]
      _ = q k := decode v hv q k
  have hcard := Fintype.card_le_of_injective (encode v) inj
  have hpow : 2 ^ Fintype.card ι ≤ 2 ^ Fintype.card κ := by
    simpa only [Fintype.card_fun, ZMod.card] using hcard
  by_contra! h
  exact (not_lt_of_ge hpow) (Nat.pow_lt_pow_right (by decide : 1 < 2) h)

end Incidence

#print axioms gradient_even
#print axioms forbidden_five_words
#print axioms incidence_card

end MathFleet.W58.BoundaryOrientation
