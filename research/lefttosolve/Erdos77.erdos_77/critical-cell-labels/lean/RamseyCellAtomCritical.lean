import RamseyCellAtom
import RamseyCellCritical

namespace Erdos77CellRules

open Finset Erdos77Rules

/-- At the critical seed order, any single class whose internal edges
respect a fixed two-factor rule has exponentially small relative mass
if the ambient completely arbitrary coloring avoids a 2k-clique. -/
theorem critical_atom_small {A : Type*} [DecidableEq A] {N k : ℕ} (big : 2^40≤k)
    (order : N=SimpleGraph.diagonalRamsey k-1)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N×Fin N→A) (a : A) (table : Bool→Bool→Bool) (K : Color (Fin N×Fin N))
    (agree : ∀x y,lab x=a→lab y=a→x≠y→K x y=gridRule (colorOf G) (colorOf H) table x y)
    (avoid : ∀c,¬∃e : Fin (2*k)↪Fin N×Fin N,mono K c e) :
    2^(k/200)*(∑w : Fin N,(univ.filter (fun v : Fin N=>lab (v,w)=a)).card)<N*N :=by
  classical
  let s:=(k+20)/21
  let C:=(k+40).choose 41
  let q:=(2:ℕ)^(k/200)
  have kb : 1099511627776≤k:=big
  have qp : 0<q:=Nat.pow_pos (by decide)
  have lower:=Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-6)/2) k (by omega) (by omega)
  have n : 2^((k-6)/2)≤N:=by omega
  have cap : (4*q)^43*C.choose 42*(60^s+41*s+C+84)≤N :=
    (cell_exponential_certificate big (le_refl q)).trans n
  have top : SimpleGraph.classicalRamsey 42 k≤C:=by
    have h:=classicalRamsey_choose_sub (by decide : 0<42) (by omega : 0<k)
    simpa only [C,show k+42-2=k+40 by omega,show (42:ℕ)-1=41 by decide] using h
  have bound : 42≤C:=
    (show 42≤(42:ℕ).choose 41 by decide).trans (Nat.choose_le_choose 41 (by omega))
  have near : k≤21*s:=by dsimp only [s];omega
  have B:=rectangular_threshold (by omega : 0<k) (by omega : 0<s) near
  obtain ⟨L,pos,small,LC,room,mass⟩:=fiber_parameters N q 42 s C (60^s) qp
    (Nat.pow_pos (by decide)) bound cap
  by_contra! dense
  obtain ⟨c,e,hit,_⟩:=atom_grid N q k 42 s C (60^s) L pos qp small bound LC top B
    room mass G H gr gb hr hb lab a table K agree dense
  obtain ⟨p⟩:=Function.Embedding.nonempty_of_card_le (α:=Fin (2*k)) (β:=Fin 42×Fin s)
    (by simp only [Fintype.card_fin,Fintype.card_prod];omega)
  exact avoid c ⟨p.trans e,fun i j ne=>hit (p i) (p j) (fun v=>ne (p.injective v))⟩

end Erdos77CellRules

#print axioms Erdos77CellRules.critical_atom_small
