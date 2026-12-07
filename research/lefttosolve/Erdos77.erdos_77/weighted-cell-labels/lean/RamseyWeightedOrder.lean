import RamseyWeightedGrid
import RamseyCellSufficient
import Mathlib.Tactic.Ring

/-! The degree-weighted finite comparison pays one factor of q per selected
row. No additional q factor is required for the number of heavy columns. -/

namespace Erdos77WeightedCells

open Erdos77Rules Erdos77CellRules

theorem weighted_size_supplies (N q t s A B : ℕ) (qp : 0 < q) (Bp : 0 < B)
    (ht : t+1 ≤ A)
    (size : (4*q)^(t+1) * (A.choose (t+1)) * (B+t*s+A+2*(t+1)) ≤ N) :
    ∃ L : ℕ, 0 < N ∧ 2*q*L ≤ N ∧ A ≤ L ∧ B+((t+1)-1)*s ≤ L ∧
      2*q*((B-1)*(N.choose (t+1))*(A.choose (t+1)))*(t+1) < (N*N)*L.choose t := by
  let P := A.choose (t+1)
  let K := (4*q)^t * P
  let D := B + t*s + A + 2*(t+1)
  let L := N/(2*q)
  have pp : 0 < P := Nat.choose_pos ht
  have kp : 0 < K := Nat.mul_pos (Nat.pow_pos (by omega)) pp
  have dp : 0 < D := by dsimp only [D]; omega
  have nlarge : 4*q*(K*D) ≤ N := by
    change (4*q)^(t+1)*P*D ≤ N at size
    rw [pow_succ] at size
    dsimp only [K]
    nlinarith only [size]
  have pos : 0 < N := (Nat.mul_pos (by omega) (Nat.mul_pos kp dp)).trans_le nlarge
  have qpos : 0 < 2*q := by omega
  have inL : 2*(K*D) ≤ L := by
    apply (Nat.le_div_iff_mul_le qpos).2
    nlinarith only [nlarge]
  have dsmall : D ≤ K*D := by
    simpa only [one_mul] using Nat.mul_le_mul_right D (show 1 ≤ K from kp)
  have room : D ≤ L := by omega
  have troom : 2*t ≤ L := by dsimp only [D] at room; omega
  have small : 2*q*L ≤ N := by
    simpa only [L, Nat.mul_comm] using Nat.div_mul_le_self N (2*q)
  have ceiling : N < (L+1)*(2*q) := by
    have split := Nat.mod_add_div N (2*q)
    have rem := Nat.mod_lt N qpos
    change N%(2*q) + 2*q*L = N at split
    nlinarith only [split, rem]
  have mu : L+1 ≤ 2*(L+1-t) := by omega
  have ratio : N-1 ≤ (4*q)*(L+1-t) := by
    have h := Nat.mul_le_mul_right (2*q) mu
    have hn : N-1 ≤ N := Nat.sub_le _ _
    nlinarith only [ceiling, h, hn]
  have transfer := choose_fiber_ratio ratio
  have chooseN : (N.choose (t+1))*(t+1) = N*((N-1).choose t) := by
    cases N with
    | zero => omega
    | succ n => exact (Nat.add_one_mul_choose_eq n t).symm
  have bsmall : B-1 < D := by dsimp only [D]; omega
  have kb := Nat.mul_lt_mul_of_pos_left bsmall kp
  have scaled := Nat.mul_lt_mul_of_pos_left kb qpos
  have headroom : 2*q*(B-1)*K < N := by
    have mid : 0 ≤ 2*q*(K*D) := Nat.zero_le _
    nlinarith only [scaled, nlarge, mid]
  have positive : 0 < L.choose t := Nat.choose_pos (by omega)
  have margin : 2*q*((B-1)*N.choose (t+1)*P)*(t+1) < (N*N)*L.choose t := by
    calc
      _ = (2*q*(B-1)*P)*(N.choose (t+1)*(t+1)) := by ring
      _ = (2*q*(B-1)*P)*N*((N-1).choose t) := by rw [chooseN]; ring
      _ ≤ (2*q*(B-1)*P)*N*((4*q)^t*L.choose t) :=
        Nat.mul_le_mul_left _ transfer
      _ = (2*q*(B-1)*K)*(N*L.choose t) := by dsimp only [K]; ring
      _ < N*(N*L.choose t) := Nat.mul_lt_mul_of_pos_right headroom (Nat.mul_pos pos positive)
      _ = _ := by ring
  refine ⟨L, pos, small, ?_, ?_, margin⟩
  · dsimp only [D] at room; omega
  · rw [Nat.add_sub_cancel]
    exact (show B+t*s≤D by dsimp only [D];omega).trans room

theorem order_forces_weighted_grid (N q k t s A B : ℕ) (qp : 0 < q) (Bp : 0 < B)
    (ht : t + 1 ≤ A) (rowR : SimpleGraph.classicalRamsey (t + 1) k ≤ A)
    (colR : SimpleGraph.classicalRamsey s k ≤ B)
    (size : (4*q)^(t+1) * (A.choose (t+1)) * (B+t*s+A+2*(t+1)) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Fin q) (f : Fin q → Fin q → Bool → Bool → Bool) :
    ∃ c, ∃ e : Fin (t+1) × Fin s ↪ Fin N × Fin N,
      mono (cellRule (colorOf G) (colorOf H) lab f) c e := by
  obtain ⟨L, pos, small, hA, disjoint, mass⟩ := weighted_size_supplies N q t s A B qp Bp ht size
  exact arbitrary_cell_grid_weighted N q k t s A B L pos qp small ht hA rowR colR disjoint mass
    G H gr gb hr hb lab f

theorem order_forces_grid_in_label {Label : Type*} [DecidableEq Label] (N q k t s A B : ℕ) (qp : 0 < q) (Bp : 0 < B)
    (ht : t + 1 ≤ A) (rowR : SimpleGraph.classicalRamsey (t + 1) k ≤ A)
    (colR : SimpleGraph.classicalRamsey s k ≤ B)
    (size : (4*q)^(t+1) * (A.choose (t+1)) * (B+t*s+A+2*(t+1)) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Label) (f : Label → Label → Bool → Bool → Bool) (a : Label)
    (density : N*N ≤ q*(∑ w : Fin N, (Finset.univ.filter (fun v : Fin N => lab (v,w)=a)).card)) :
    ∃ c, ∃ e : Fin (t+1) × Fin s ↪ Fin N × Fin N,
      mono (cellRule (colorOf G) (colorOf H) lab f) c e ∧ (∀ z, lab (e z) = a) := by
  obtain ⟨L, pos, small, hA, disjoint, mass⟩ := weighted_size_supplies N q t s A B qp Bp ht size
  exact weighted_grid_in_label N q k t s A B L pos qp small ht hA rowR colR disjoint mass
    G H gr gb hr hb lab f a density

theorem order_forces_weighted_atom {Label : Type*} [DecidableEq Label] (N q k t s A B : ℕ) (qp : 0 < q) (Bp : 0 < B)
    (ht : t + 1 ≤ A) (rowR : SimpleGraph.classicalRamsey (t + 1) k ≤ A)
    (colR : SimpleGraph.classicalRamsey s k ≤ B)
    (size : (4*q)^(t+1) * (A.choose (t+1)) * (B+t*s+A+2*(t+1)) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Label) (f : Label → Label → Bool → Bool → Bool) (a : Label)
    (density : N*N ≤ q*(∑ w : Fin N, (Finset.univ.filter (fun v : Fin N => lab (v,w)=a)).card)) :
    ∃ c, ∃ e : Fin (t+1) × Fin s ↪ Fin N × Fin N,
      mono (cellRule (colorOf G) (colorOf H) lab f) c e := by
  obtain ⟨L, pos, small, hA, disjoint, mass⟩ := weighted_size_supplies N q t s A B qp Bp ht size
  exact arbitrary_cell_atom_weighted N q k t s A B L pos qp small ht hA rowR colR disjoint mass
    G H gr gb hr hb lab f a density

end Erdos77WeightedCells

#print axioms Erdos77WeightedCells.order_forces_weighted_grid
#print axioms Erdos77WeightedCells.weighted_size_supplies
#print axioms Erdos77WeightedCells.order_forces_weighted_atom
#print axioms Erdos77WeightedCells.order_forces_grid_in_label
