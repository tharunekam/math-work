import RamseyCellSufficient
import RamseyGridBinomial
import Mathlib.Data.Nat.Choose.Sum

namespace Erdos77CellRules

open Finset Erdos77Rules

/-- Exact weighted-binomial certificate for the rectangular off-diagonal index. -/
theorem choose_twenty_two (s : ℕ) : (22*s).choose s≤60^s :=by
  let n:=22*s
  have inRange : s<n+1:=by dsimp only [n];omega
  have term : (1:ℕ)^s*21^(n-s)*(n.choose s)≤
      ∑i∈range (n+1),(1:ℕ)^i*21^(n-i)*(n.choose i) :=
    single_le_sum (f:=fun i : ℕ=>(1:ℕ)^i*21^(n-i)*n.choose i)
      (fun _ _=>Nat.zero_le _) (mem_range.mpr inRange)
  have expanded : (∑i∈range (n+1),(1:ℕ)^i*21^(n-i)*n.choose i)=(1+21)^n:=by
    simpa only [Nat.cast_id] using (add_pow (1:ℕ) 21 n).symm
  rw [expanded] at term
  have sub : n-s=21*s:=by dsimp [n];omega
  have total : (21^(21*s):ℕ)*(n.choose s)≤(22^22)^s :=by
    simpa only [one_pow,one_mul,sub,n,pow_mul,show (1:ℕ)+21=22 by decide] using term
  have base : (22:ℕ)^22≤21^21*60:=by decide
  have up:=Nat.pow_le_pow_left base s
  rw [mul_pow ((21:ℕ)^21) 60 s,←pow_mul (21:ℕ) 21 s] at up
  have h:=total.trans up
  by_contra! bad
  have fp : 0<(21:ℕ)^(21*s):=Nat.pow_pos (by decide)
  exact (Nat.not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_left bad fp)

theorem rectangular_threshold {k s : ℕ} (kp : 0<k) (sp : 0<s) (rangeK : k≤21*s) :
    SimpleGraph.classicalRamsey s k≤60^s :=by
  let a:=k+s-2
  have h:=classicalRamsey_choose_sub sp kp
  change SimpleGraph.classicalRamsey s k≤a.choose (s-1) at h
  have step : a.choose (s-1)≤(a+1).choose ((s-1)+1):=by
    rw [Nat.choose_succ_succ]
    omega
  rw [show s-1+1=s by omega] at step
  have room : a+1≤22*s:=by dsimp only [a];omega
  exact h.trans (step.trans ((Nat.choose_le_choose s room).trans (choose_twenty_two s)))

/-- A finite obstruction to doubling the clique threshold with any coloring
of the individual N² cells into q labels. It is uniform in both input graphs. -/
theorem arbitrary_cell_doubling (N k q : ℕ) (hk : 2≤k) (qp : 0<q)
    (letS : ℕ) (near : k≤21*letS)
    (cap : (4*q)^43*(((k+40).choose 41).choose 42)*
      (60^letS+41*letS+(k+40).choose 41+84)≤N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (lab : Fin N×Fin N→Fin q) (f : Fin q→Fin q→Bool→Bool→Bool) :
    ∃c,∃e : Fin (2*k)↪Fin N×Fin N,mono (cellRule (colorOf G) (colorOf H) lab f) c e :=by
  have top : SimpleGraph.classicalRamsey 42 k≤(k+40).choose 41:=by
    have h:=classicalRamsey_choose_sub (by decide : 0<42) (by omega : 0<k)
    simpa only [show k+42-2=k+40 by omega,show (42:ℕ)-1=41 by decide] using h
  have bound : 42≤(k+40).choose 41:=
    (show 42≤(42:ℕ).choose 41 by decide).trans (Nat.choose_le_choose 41 (by omega))
  have sec:=rectangular_threshold (by omega : 0<k) (by omega : 0<letS) near
  obtain ⟨c,e,hit⟩:=order_forces_cell_grid N q k 42 letS ((k+40).choose 41) (60^letS)
    qp (Nat.pow_pos (by decide)) bound top sec cap G H gr gb hr hb lab f
  obtain ⟨p⟩:=Function.Embedding.nonempty_of_card_le (α:=Fin (2*k)) (β:=Fin 42×Fin letS)
    (by simp only [Fintype.card_fin,Fintype.card_prod];omega)
  exact ⟨c,p.trans e,fun i j ne=>hit (p i) (p j) (fun v=>ne (p.injective v))⟩

end Erdos77CellRules

#print axioms Erdos77CellRules.choose_twenty_two
#print axioms Erdos77CellRules.rectangular_threshold
#print axioms Erdos77CellRules.arbitrary_cell_doubling
