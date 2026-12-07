import Mathlib

namespace Erdos132.FiniteVisibility
open Finset
open scoped Classical

private theorem transpose {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (Q : Finset β) (hit : α→β→Prop) : 
    (∑x∈P,(Q.filter (hit x)).card) = ∑y∈Q,(P.filter (fun x=>hit x y)).card := by
  classical
  calc
    _ = ∑x∈P,∑y∈Q,if hit x y then (1:ℕ) else 0 := by
      exact sum_congr rfl (fun x _=>(Finset.sum_boole _ _).symm)
    _ = ∑y∈Q,∑x∈P,if hit x y then (1:ℕ) else 0 := sum_comm
    _ = _ := sum_congr rfl (fun y _=>Finset.sum_boole _ _)

/-- Finite averaging for the disk experiment, expressed as integral counts.
An element of P is a light-site hit-pair. An element of Q is a labelling.
The second inequality says each labelling has at most two witnesses per
selected disk. The third records the expected number of selected disks. -/
theorem pair_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (P : Finset α) (Q : Finset β) (Qpos : Q.Nonempty) (hit : α→β→Prop)
    (selected : β→ℕ) (q J c : ℕ)
    (visible : ∀x∈P,Q.card≤(8*q^2*J^2)*(Q.filter (hit x)).card)
    (cap : ∀y∈Q,(P.filter (fun x=>hit x y)).card≤2*selected y)
    (selection : (2*J)*(∑y∈Q,selected y)≤Q.card*c) :
    P.card≤8*q^2*J*c := by
  classical
  let F := 8*q^2*J^2
  have lhs : P.card*Q.card ≤ F*(∑x∈P,(Q.filter (hit x)).card) := by
    calc
      _ = ∑_x∈P,Q.card := by simp
      _ ≤ ∑x∈P,F*(Q.filter (hit x)).card := sum_le_sum visible
      _ = _ := (Finset.mul_sum ..).symm
  rw [transpose] at lhs
  have counts : (∑y∈Q,(P.filter (fun x=>hit x y)).card)≤2*∑y∈Q,selected y := by
    rw [Finset.mul_sum]
    exact sum_le_sum cap
  have all := lhs.trans (Nat.mul_le_mul_left F counts)
  have calc₁ : F*(2*∑y∈Q,selected y) = (8*q^2*J)*((2*J)*(∑y∈Q,selected y)) := by
    dsimp [F]
    ring
  rw [calc₁] at all
  have main := all.trans (Nat.mul_le_mul_left (8*q^2*J) selection)
  have right : (8*q^2*J)*(Q.card*c)=(8*q^2*J*c)*Q.card := by ring
  rw [right] at main
  exact Nat.le_of_mul_le_mul_right main Qpos.card_pos

/-- Localizing all upper-ranked incidences to heavy sites and centres. -/
theorem heavy_card (K h c : ℕ) (Kpos : 0<K)
    (budget : (8*K^2)*h≤(4*K^2)*(c+h)) : h≤c := by
  have id : (8*K^2)*h=(4*K^2)*(h+h) := by ring
  rw [id] at budget
  have pos : 0<4*K^2 := by positivity
  have e := Nat.le_of_mul_le_mul_left budget pos
  omega

/-- Combines the light-pair count and the heavy incidence cap. -/
theorem excess_bound (q K c surplus light heavy : ℕ)
    (split : surplus≤light+heavy)
    (sparse : light≤8*q^2*(8*K^2)*c)
    (dense : heavy≤16*K*q*c) :
    surplus≤(64*q^2*K^2+16*q*K)*c := by
  calc
    _ ≤ light+heavy := split
    _ ≤ 8*q^2*(8*K^2)*c+16*K*q*c := Nat.add_le_add sparse dense
    _ = _ := by ring

end Erdos132.FiniteVisibility
#print axioms Erdos132.FiniteVisibility.pair_bound
#print axioms Erdos132.FiniteVisibility.heavy_card
#print axioms Erdos132.FiniteVisibility.excess_bound
