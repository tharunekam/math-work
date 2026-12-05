import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

namespace Erdos132.RingRarityBudget

open Finset
open scoped Classical

/-- A finite set of cross pairs supplies enough different lengths whenever
each length is realized by at most k such pairs. -/
theorem cross_capacity {X Y : Type*} [DecidableEq Y] (S : Finset X) (length : X → Y) {k : ℕ}
    (bound : ∀ d ∈ S.image length, (S.filter (fun p => length p=d)).card ≤ k) :
    S.card ≤ k*(S.image length).card := by
  classical
  calc
    S.card = ∑ d ∈ S.image length, (S.filter (fun p => length p=d)).card :=
      card_eq_sum_card_image length S
    _ ≤ ∑ _d ∈ S.image length, k := Finset.sum_le_sum bound
    _ = _ := by simp [Nat.mul_comm]

/-- Every cross length is either rare or is present between two inner sites. -/
theorem cross_spectrum_card {Y : Type*} [DecidableEq Y] (C I R : Finset Y)
    (covered : ∀ d ∈ C, d ∉ I → d ∈ R) : C.card ≤ R.card+I.card := by
  classical
  have sub : C ⊆ R ∪ I := by
    intro d hd
    by_cases hi : d ∈ I
    · exact mem_union_right _ hi
    · exact mem_union_left _ (covered d hd hi)
  exact (card_le_card sub).trans (card_union_le _ _)

/-- For different cyclic orders with the smaller order not dividing the larger one,
m is at least twice the gcd and n is at least three times the gcd. -/
theorem order_gaps {n m : ℕ} (larger : m<n) (positive : 0<m) (notDiv : ¬m ∣ n) :
    2*(n.gcd m) ≤ m ∧ 3*(n.gcd m) ≤ n := by
  let g := n.gcd m
  have gm : g ∣ m := Nat.gcd_dvd_right n m
  have gn : g ∣ n := Nat.gcd_dvd_left n m
  have le : g ≤ m := Nat.le_of_dvd positive gm
  have smaller : g<m := by
    by_contra! h
    have eq : g=m := by omega
    exact notDiv (eq ▸ gn)
  obtain ⟨a,ma⟩ := gm
  obtain ⟨b,nb⟩ := gn
  have a2 : 2 ≤ a := by
    by_contra! low
    have product := Nat.mul_le_mul_left g (show a ≤ 1 by omega)
    rw [Nat.mul_one,←ma] at product
    omega
  have twice : 2*g ≤ m := by
    rw [ma,Nat.mul_comm 2 g]
    exact Nat.mul_le_mul_left g a2
  have b3 : 3 ≤ b := by
    by_contra! low
    have product := Nat.mul_le_mul_left g (show b ≤ 2 by omega)
    rw [←nb,Nat.mul_comm g 2] at product
    omega
  refine ⟨twice,?_⟩
  calc
    3*(n.gcd m) = g*3 := Nat.mul_comm 3 g
    _ ≤ g*b := Nat.mul_le_mul_left g b3
    _ = n := nb.symm

theorem coverage_lower {n m C : ℕ} (larger : m<n) (positive : 0<m) (notDiv : ¬m ∣ n)
    (capacity : n*m ≤ 2*(n.gcd m)*C) : n ≤ C ∧ 3*m ≤ 2*C := by
  let g := n.gcd m
  have gp : 0<g := Nat.gcd_pos_of_pos_left m (by omega)
  obtain ⟨sm,big⟩ := order_gaps larger positive notDiv
  have bound : n*m ≤ g*(2*C) := by simpa [g,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using capacity
  have countN : g*(2*n) ≤ g*(2*C) := by
    calc
      _ = n*(2*g) := by ring
      _ ≤ n*m := Nat.mul_le_mul_left n sm
      _ ≤ _ := bound
  have countM : g*(3*m) ≤ g*(2*C) := by
    calc
      _ = (3*g)*m := by ring
      _ ≤ n*m := Nat.mul_le_mul_right m big
      _ ≤ _ := bound
  have p := Nat.le_of_mul_le_mul_left countN gp
  exact ⟨by omega,Nat.le_of_mul_le_mul_left countM gp⟩

/-- The number of rare lengths is at least one fifth of the site count if
the inner spectrum has cardinality at most m. -/
theorem linear_fifth {n m C I R : ℕ} (larger : m<n) (positive : 0<m) (notDiv : ¬m ∣ n)
    (capacity : n*m ≤ 2*(n.gcd m)*C) (covered : C ≤ R+I) (inner : I ≤ m) : n+m ≤ 5*R := by
  obtain ⟨outer,inside⟩ := coverage_lower larger positive notDiv capacity
  omega

/-- Inverse pairing of the inner polygon's chord directions improves the factor to two fifths. -/
theorem linear_two_fifths {n m C I R : ℕ} (larger : m<n) (positive : 0<m) (notDiv : ¬m ∣ n)
    (capacity : n*m ≤ 2*(n.gcd m)*C) (covered : C ≤ R+I) (inner : 2*I ≤ m) : 2*(n+m) ≤ 5*R := by
  obtain ⟨outer,inside⟩ := coverage_lower larger positive notDiv capacity
  omega

end Erdos132.RingRarityBudget
#print axioms Erdos132.RingRarityBudget.cross_capacity
#print axioms Erdos132.RingRarityBudget.cross_spectrum_card
#print axioms Erdos132.RingRarityBudget.order_gaps
#print axioms Erdos132.RingRarityBudget.coverage_lower
#print axioms Erdos132.RingRarityBudget.linear_fifth
#print axioms Erdos132.RingRarityBudget.linear_two_fifths
