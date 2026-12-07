import RamseyHalfTracePascal
import Support
import Mathlib.Data.Nat.Choose.Sum

namespace Erdos77HalfTrace

open Finset SimpleGraph

/-- The central entry exceeds the average of its row of Pascal's triangle. -/
theorem row_average (n : ℕ) : 2^n≤(n+1)*n.choose (n/2) := by
  calc
    _ = ∑ i ∈ range (n+1), n.choose i := (Nat.sum_range_choose n).symm
    _ ≤ ∑ _i ∈ range (n+1), n.choose (n/2) := Finset.sum_le_sum fun i _ => Nat.choose_le_middle i n
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]

/-- A polynomial loss from 4^k suffices to fill the available slots.
Using the pinned middle row directly saves one in the first denominator. -/
theorem slot_power (t : ℕ) (positive : 0<t) :
    let k := 2*t+1
    4^k≤4*(k-1)*(k+1)*((k-2).choose (t-1)*k.choose t) := by
  let k := 2*t+1
  change 4^k≤4*(k-1)*(k+1)*((k-2).choose (t-1)*k.choose t)
  have left := row_average (k-2)
  have right := row_average k
  rw [show (k-2)/2=t-1 by dsimp [k]; omega,show k-2+1=k-1 by dsimp [k]; omega] at left
  rw [show k/2=t by dsimp [k]; omega] at right
  calc
    _ = 2^(2*k) := by rw [Nat.pow_mul]
    _ = 2^((2+(k-2))+k) := by congr 1; dsimp [k]; omega
    _ = 4*(2^(k-2)*2^k) := by rw [Nat.pow_add 2 (2+(k-2)) k,Nat.pow_add 2 2 (k-2)]; ac_rfl
    _ ≤ 4*(((k-1)*(k-2).choose (t-1))*((k+1)*k.choose t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul left right)
    _ = _ := by ac_rfl

/-- For a finite odd index satisfying the stated bound on its actual
Ramsey order, the full trace-and-incidence system has an explicit model. -/
theorem canonical_odd_profile (t : ℕ) (positive : 0<t)
    (room : 4*(2*t)*(2*t+2)*(diagonalRamsey (2*t+1)-1)≤4^(2*t+1)) :
    ∃ B : Finset (Finset (Fin (2*t)) × Finset (Fin (2*t+1))),
      B.card=2*(diagonalRamsey (2*t+1)-1) ∧
      (∀ p∈B,p.1.card=t ∧ p.2.card=t) ∧
      (∀ z,(B.filter (fun p => z∈p.1)).card=diagonalRamsey (2*t+1)-1) ∧
      (∀ T : Finset (Fin (2*t)),1+(B.filter (fun p => p.1⊆T)).card≤(2*t+1+T.card).choose T.card) := by
  classical
  let k := 2*t+1
  let D := diagonalRamsey k-1
  let C := (k-2).choose (t-1)*k.choose t
  let q := 4*(k-1)*(k+1)
  have qpos : 0<q := by
    dsimp [q]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (by dsimp [k]; omega)) (by omega)
  have capped : q*D≤4^k := by
    change 4*((2*t+1)-1)*((2*t+1)+1)*D≤4^k
    rw [show 2*t+1-1=2*t by omega]
    exact room
  have scaled : q*D≤q*C := capped.trans (slot_power t positive)
  rw [Nat.mul_comm q D,Nat.mul_comm q C] at scaled
  have cap := Nat.le_of_mul_le_mul_right scaled qpos
  let I := (Finset.univ : Finset (Fin (2*t)))
  let U := (Finset.univ : Finset (Fin (2*t+1)))
  let pin : Fin (2*t) := ⟨0,by omega⟩
  have budget : D≤(I.card-1).choose (t-1)*U.card.choose t := by
    simpa only [I,U,C,k,Finset.card_univ,Fintype.card_fin,show 2*t+1-2=2*t-1 by omega] using cap
  obtain ⟨B,count,parts,coords,faces⟩ := complete_face_profile I U pin t D positive (Finset.mem_univ _) (by simp [I]) budget
  refine ⟨B,count,?_,fun z => coords z (Finset.mem_univ _),?_⟩
  · intro p hp
    exact ⟨(parts p hp).2.1,(Finset.mem_powersetCard.mp (parts p hp).2.2).2⟩
  · intro T
    simpa only [U,Finset.card_univ,Fintype.card_fin] using faces T

end Erdos77HalfTrace

#print axioms Erdos77HalfTrace.row_average
#print axioms Erdos77HalfTrace.slot_power
#print axioms Erdos77HalfTrace.canonical_odd_profile
