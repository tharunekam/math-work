import RamseyCellGrid
import Mathlib.Data.Nat.Choose.Bounds

namespace Erdos77CellRules

open Erdos77Rules

/-- Bound the loss from choosing a row t-subset from a smaller fiber. -/
theorem choose_fiber_ratio {N L t u : ℕ} (ratio : N≤u*(L+1-t)) :
    N.choose t≤u^t*L.choose t :=by
  have h : t.factorial*N.choose t≤t.factorial*(u^t*L.choose t) :=by
    calc
      t.factorial*N.choose t = N.descFactorial t :=(Nat.descFactorial_eq_factorial_mul_choose _ _).symm
      _ ≤ N^t :=Nat.descFactorial_le_pow _ _
      _ ≤ (u*(L+1-t))^t :=Nat.pow_le_pow_left ratio _
      _ = u^t*(L+1-t)^t :=Nat.mul_pow _ _ _
      _ ≤ u^t*L.descFactorial t :=Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
      _ = _ :=by rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_left_comm (u^t) t.factorial]
  by_contra! bad
  exact (Nat.not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left bad (Nat.factorial_pos _))

/-- Integral common-fiber parameters extracted separately for any
coloring that agrees with the seed table on a distinguished set. -/
theorem fiber_parameters (N q t s A B : ℕ) (qp : 0<q) (Bp : 0<B) (ht : t≤A)
    (size : (4*q)^(t+1)*(A.choose t)*(B+(t-1)*s+A+2*t)≤N) :
    ∃L,0<N ∧ 2*q*L≤N ∧ A≤L ∧ B+(t-1)*s≤L ∧
      (B-1)*(N.choose t)*(A.choose t)<L*(L.choose t) :=by
  let P:=A.choose t
  let D:=B+(t-1)*s+A+2*t
  let K:=(4*q)^t*P
  let L:=N/(2*q)
  have pp : 0<P:=Nat.choose_pos ht
  have kp : 0<K:=Nat.mul_pos (Nat.pow_pos (by omega)) pp
  have dp : 0<D:=by dsimp [D];omega
  have nlarge : 4*q*(K*D)≤N:=by
    change (4*q)^(t+1)*P*D≤N at size
    rw [pow_succ] at size
    dsimp [K]
    nlinarith only [size]
  have pos : 0<N:=(Nat.mul_pos (by omega) (Nat.mul_pos kp dp)).trans_le nlarge
  have divpos : 0<2*q:=by omega
  have two : 2*(K*D)≤L:=by
    apply (Nat.le_div_iff_mul_le divpos).2
    nlinarith only [nlarge]
  have kd : D≤K*D:=by
    have z:=Nat.mul_le_mul_right D (show 1≤K from kp)
    simpa using z
  have room : D≤L:=by omega
  have tspace : 2*t≤L:=by dsimp [D] at room;omega
  have small : 2*q*L≤N:=by
    simpa only [L,Nat.mul_comm] using Nat.div_mul_le_self N (2*q)
  have high : N<(L+1)*(2*q):=by
    have z:=Nat.mod_add_div N (2*q)
    have rem:=Nat.mod_lt N divpos
    change N%(2*q)+2*q*L=N at z
    nlinarith only [z,rem]
  have res : L+1≤2*(L+1-t):=by omega
  have ratio : N≤(4*q)*(L+1-t):=by
    have z:=Nat.mul_le_mul_right (2*q) res
    nlinarith only [high,z]
  have transfer:=choose_fiber_ratio ratio
  have many : 0<L.choose t:=Nat.choose_pos (by omega)
  have bsmall : B-1<D:=by dsimp only [D];omega
  have strict : K*(B-1)<L:=by have z:=Nat.mul_lt_mul_of_pos_left bsmall kp;omega
  have fin : (B-1)*(N.choose t)*P<L*(L.choose t):=by
    have z:=Nat.mul_le_mul (Nat.mul_le_mul_left (B-1) transfer) (Nat.le_refl P)
    have lt:=Nat.mul_lt_mul_of_pos_right strict many
    dsimp only [K] at lt
    nlinarith only [z,lt]
  refine ⟨L,pos,small,?_,?_,fin⟩
  · dsimp only [D] at room;omega
  · dsimp only [D] at room;omega

/-- A single sufficient integer comparison for an arbitrary cell label table. -/
theorem order_forces_cell_grid (N q k t s A B : ℕ) (qp : 0<q) (Bp : 0<B) (ht : t≤A)
    (rowR : SimpleGraph.classicalRamsey t k≤A) (colR : SimpleGraph.classicalRamsey s k≤B)
    (size : (4*q)^(t+1)*(A.choose t)*(B+(t-1)*s+A+2*t)≤N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N×Fin N→Fin q) (f : Fin q→Fin q→Bool→Bool→Bool) :
    ∃c,∃e : Fin t×Fin s↪Fin N×Fin N,mono (cellRule (colorOf G) (colorOf H) lab f) c e :=by
  obtain ⟨L,pos,small,hA,disjoint,mass⟩:=fiber_parameters N q t s A B qp Bp ht size
  exact arbitrary_cell_grid N q k t s A B L pos qp small ht hA rowR colR disjoint mass
    G H gr gb hr hb lab f

end Erdos77CellRules

#print axioms Erdos77CellRules.choose_fiber_ratio
#print axioms Erdos77CellRules.fiber_parameters
#print axioms Erdos77CellRules.order_forces_cell_grid
