import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.PopularCenterBudget

open Finset
open scoped Classical

/-- Each popular colour consumes at least 2(k+1) incidences among the k
exceptional sites. Double counting those incidences gives a global bound.
The ordinary sites only need the degree cap at popular colours. -/
theorem popular {α β : Type*} [DecidableEq α] (U E : Finset α) (P : Finset β)
    (sub : E ⊆ U) (deg : α → β → ℕ)
    (mass : ∀ x ∈ E, ∑ d ∈ P, deg x d ≤ U.card-1)
    (ordinary : ∀ x ∈ U \ E, ∀ d ∈ P, deg x d ≤ 2)
    (large : ∀ d ∈ P, 2*(U.card+1) ≤ ∑ x ∈ U, deg x d) :
    2*(E.card+1)*P.card ≤ E.card*(U.card-1) := by
  classical
  let G := U \ E
  have disj : Disjoint G E := by
    apply disjoint_left.mpr
    intro x hx
    exact (mem_sdiff.mp hx).2
  have cover : G∪E=U := sdiff_union_of_subset sub
  have count : G.card+E.card=U.card := by rw [←card_union_of_disjoint disj,cover]
  have per (d : β) (hd : d∈P) : 2*(E.card+1) ≤ ∑ x ∈ E, deg x d := by
    have sum : (∑ x ∈ U, deg x d) = (∑ x ∈ G, deg x d)+(∑ x ∈ E, deg x d) := by
      calc
        _ = ∑ x ∈ G∪E, deg x d := by rw [cover]
        _ = _ := sum_union disj
    have cap : (∑ x ∈ G, deg x d) ≤ 2*G.card := calc
      _ ≤ ∑ _x ∈ G, 2 := sum_le_sum (fun x hx => ordinary x hx d hd)
      _ = _ := by simp [Nat.mul_comm]
    have h := large d hd
    rw [sum] at h
    omega
  calc
    _ = ∑ _d ∈ P, 2*(E.card+1) := by simp [Nat.mul_comm]
    _ ≤ ∑ d ∈ P, ∑ x ∈ E, deg x d := sum_le_sum per
    _ = ∑ x ∈ E, ∑ d ∈ P, deg x d := sum_comm
    _ ≤ ∑ _x ∈ E, (U.card - 1) := sum_le_sum mass
    _ = _ := by simp

/-- With one pin of degree at most two at every colour, bounded rarity forces
many exceptional sites. This purely arithmetic implication allows empty sets. -/
theorem with_ordinary_pin (n k p r : ℕ) (popular : 2*(k+1)*p ≤ k*(n-1))
    (pin : n-1 ≤ 2*(p+r)) : n-1 ≤ 2*(k+1)*r := by
  have h := Nat.mul_le_mul_left (k+1) pin
  nlinarith only [h,popular]

/-- If only popular colours have bounded degrees at the ordinary sites, the
total rare incidences at those sites give an unconditional lower bound. -/
theorem with_rare_mass (n k g p r : ℕ) (popular : 2*(k+1)*p ≤ k*(n-1))
    (counts : g*(n-1) ≤ g*(2*p)+2*n*r) : g*(n-1) ≤ 2*n*(k+1)*r := by
  have inc := Nat.mul_le_mul_left (k+1) counts
  have pop := Nat.mul_le_mul_left g popular
  nlinarith only [inc,pop]

/-- A bound on the total number of sites in terms of rare colours and
exceptional centers alone. -/
theorem total_size (g k r : ℕ) (h : g*(g+k-1) ≤ 2*(g+k)*(k+1)*r) :
    g+k ≤ (2*r+1)*(k+1) := by
  cases g with
  | zero =>
    simp only [Nat.zero_add]
    calc
      k ≤ 1*(k+1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (show 1 ≤ 2*r+1 by omega)
  | succ g =>
    change (g+1)*(g+1+k-1) ≤ 2*(g+1+k)*(k+1)*r at h
    rw [show g+1+k-1=g+k by omega] at h
    by_contra! small
    have product := Nat.mul_lt_mul_of_pos_left small (show 0 < g+1+k by omega)
    nlinarith only [h,product,Nat.zero_le k]

end Erdos132.PopularCenterBudget
#print axioms Erdos132.PopularCenterBudget.popular
#print axioms Erdos132.PopularCenterBudget.with_ordinary_pin
#print axioms Erdos132.PopularCenterBudget.with_rare_mass
#print axioms Erdos132.PopularCenterBudget.total_size
