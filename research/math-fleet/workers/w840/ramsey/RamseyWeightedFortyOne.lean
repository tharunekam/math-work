import RamseyWeightedOrder
import RamseyGridBinomial
import RamseyWeightedArithmetic

namespace Erdos77WeightedCells

open Finset Erdos77Rules Erdos77CellRules

theorem rectangular_forty_one {k l : ℕ} (kp : 0<k) (lp : 0<l) (room : k≤41*l) :
    SimpleGraph.classicalRamsey (2*l) k ≤ 3258^l := by
  let a := k+2*l-2
  have bound := classicalRamsey_choose_sub (by omega : 0<2*l) kp
  change SimpleGraph.classicalRamsey (2*l) k ≤ a.choose (2*l-1) at bound
  have addOne : a.choose (2*l-1) ≤ (a+1).choose ((2*l-1)+1) := by
    rw [Nat.choose_succ_succ]
    omega
  rw [show 2*l-1+1=2*l by omega] at addOne
  have extent : a+1 ≤ 43*l := by dsimp [a]; omega
  exact bound.trans (addOne.trans ((Nat.choose_le_choose (2*l) extent).trans (choose_forty_three l)))

theorem doubled_clique_in_label {Label : Type*} [DecidableEq Label]
    (N k q l : ℕ) (hk : 2≤k) (qp : 0<q) (room : k≤41*l)
    (cap : (4*q)^41 * (((k+39).choose 40).choose 41) *
      (3258^l+40*(2*l)+(k+39).choose 40+82) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Label) (f : Label → Label → Bool → Bool → Bool) (a : Label)
    (density : N*N ≤ q*(∑ w : Fin N, (univ.filter (fun v : Fin N => lab (v,w)=a)).card)) :
    ∃ c, ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono (cellRule (colorOf G) (colorOf H) lab f) c e ∧ (∀ z, lab (e z) = a) := by
  have first : SimpleGraph.classicalRamsey 41 k ≤ (k+39).choose 40 := by
    have h := classicalRamsey_choose_sub (by decide : 0<41) (by omega : 0<k)
    simpa only [show k+41-2=k+39 by omega, show (41:ℕ)-1=40 by decide] using h
  have count : 41 ≤ (k+39).choose 40 :=
    (show 41≤(41:ℕ).choose 40 by decide).trans (Nat.choose_le_choose 40 (by omega))
  have second := rectangular_forty_one (by omega : 0<k) (by omega : 0<l) room
  obtain ⟨c,e,hit,inside⟩ := order_forces_grid_in_label N q k 40 (2*l) ((k+39).choose 40) (3258^l)
    qp (Nat.pow_pos (by decide)) count first second cap G H gr gb hr hb lab f a density
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin (2*k)) (β:=Fin 41 × Fin (2*l))
    (by simp only [Fintype.card_fin,Fintype.card_prod]; omega)
  exact ⟨c,p.trans e,fun i j ne => hit (p i) (p j) (fun eq => ne (p.injective eq)),fun z => inside (p z)⟩

theorem doubling_of_one_heavy_label {Label : Type*} [DecidableEq Label]
    (N k q l : ℕ) (hk : 2≤k) (qp : 0<q) (room : k≤41*l)
    (cap : (4*q)^41 * (((k+39).choose 40).choose 41) *
      (3258^l+40*(2*l)+(k+39).choose 40+82) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N × Fin N → Label) (f : Label → Label → Bool → Bool → Bool) (a : Label)
    (density : N*N ≤ q*(∑ w : Fin N, (univ.filter (fun v : Fin N => lab (v,w)=a)).card)) :
    ∃ c, ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono (cellRule (colorOf G) (colorOf H) lab f) c e := by
  obtain ⟨c,e,hit,_⟩ := doubled_clique_in_label N k q l hk qp room cap G H gr gb hr hb lab f a density
  exact ⟨c,e,hit⟩

end Erdos77WeightedCells

#print axioms Erdos77WeightedCells.rectangular_forty_one
#print axioms Erdos77WeightedCells.doubling_of_one_heavy_label
#print axioms Erdos77WeightedCells.doubled_clique_in_label
