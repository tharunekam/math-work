import RamseyTraceGeneric
import RamseyTraceReserve
import RamseyOverlapRatio

namespace Erdos77TraceReserve

open Finset SimpleGraph

private def endpointCost (n t : ℕ) : ℕ :=
  ((n-t+1).ascFactorial t/t.factorial)*((n+1).ascFactorial t/t.factorial)

private theorem endpoint_eq (n t : ℕ) (le : t≤n) :
    n.choose t*(n+t).choose t=endpointCost n t := by
  have first := Nat.choose_eq_asc_factorial_div_factorial (n-t) t
  rw [Nat.sub_add_cancel le] at first
  rw [first,Nat.choose_eq_asc_factorial_div_factorial]
  rfl

set_option exponentiation.threshold 2000 in
set_option maxRecDepth 10000 in
private theorem small_table : ∀ j : Fin 18, (j.val<2) ∨
    (j.val+1)*((25*j.val+24)+endpointCost (25*j.val+24) j.val)≤2*2^((25*j.val-2)/2) := by
  decide

/-- The numerator reserve controls the cost of small traces and the
maximum clique itself. The finite table has only sixteen nontrivial rows. -/
theorem ramsey_reserve (k : ℕ) (large : 3≤k) :
    (k/25+1)*(k+k.choose (k/25)*(k+k/25).choose (k/25))≤2*(diagonalRamsey k-1) := by
  by_cases tiny : k<25
  · have zero : k/25=0 := by omega
    simp only [zero,Nat.choose_zero_right,Nat.one_mul]
    have h := Erdos77Bounds.le_diagonalRamsey k
    omega
  have original := Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-2)/2) k (by omega) (by omega)
  have D : 2^((k-2)/2)≤diagonalRamsey k-1 := by omega
  apply Nat.le_trans _ (Nat.mul_le_mul_left 2 D)
  let t := k/25
  have segment (l u : ℕ) (lo : l≤k) (hi : k≤u)
      (cap : (t+1)*(u+endpointCost u t)≤2*2^((l-2)/2)) :
      (t+1)*(k+k.choose t*(k+t).choose t)≤2*2^((k-2)/2) := by
    have tBound : t≤u := by dsimp [t]; omega
    have ab := Nat.mul_le_mul (Nat.choose_le_choose t hi) (Nat.choose_le_choose t (by omega : k+t≤u+t))
    rw [endpoint_eq u t tBound] at ab
    exact ((Nat.mul_le_mul_left (t+1) (Nat.add_le_add hi ab)).trans cap).trans
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega)))
  by_cases initial : k<50
  · have one : t=1 := by dsimp [t]; omega
    by_cases first : k<40
    · apply segment 25 39 (by omega) (by omega)
      rw [one]
      decide
    · apply segment 40 49 (by omega) (by omega)
      rw [one]
      decide
  by_cases small : k<450
  · have ht : 2≤t := by dsimp [t]; omega
    have bound : t<18 := by dsimp [t]; omega
    have tab := (small_table ⟨t,bound⟩).resolve_left (by omega)
    exact segment (25*t) (25*t+24) (by dsimp [t]; omega) (by dsimp [t]; omega) tab
  have l := Erdos77Traces.choose_tilted 24 (k-t) t
  rw [show k-t+t=k by dsimp [t]; omega] at l
  have reserved := tilted_reserve k _ _ (by omega) l (Erdos77Traces.choose_tilted 25 k t)
  have poly : (t+1)*k≤2^((k-2)/2) :=
    (Nat.mul_le_mul_right k (show t+1≤k by dsimp [t]; omega)).trans (square_under_first_moment k (by omega))
  change (t+1)*(k+_)≤_
  rw [Nat.mul_add]
  change (t+1)*(k.choose t*(k+t).choose t)≤_ at reserved
  omega

/-- A denominator-aware version of the maximum-clique trace count saves
the entire additive degree allowance. -/
theorem degree_twenty_five {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (large : 3≤k) (v : V)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    G.degree v≤25*(diagonalRamsey k-1) := by
  classical
  let S := G.neighborFinset v
  let t := k/25
  let D := diagonalRamsey k-1
  let F : Finset (Finset V) := S.powerset.filter (fun J : Finset V => G.IsClique (J : Set V))
  obtain ⟨I,hF,hmax⟩ := Finset.exists_max_image F Finset.card (show F.Nonempty from ⟨∅,by simp [F]⟩)
  have mem := Finset.mem_filter.mp hF
  have hI : I⊆S := Finset.mem_powerset.mp mem.1
  have cl : G.IsClique (I : Set V) := mem.2
  have maximal (J : Finset V) (hs : J⊆S) (hc : G.IsClique (J : Set V)) : J.card≤I.card :=
    hmax J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hc⟩)
  have mk : I.card<k := by
    by_contra! big
    have core : G.IsNClique I.card I := ⟨cl,rfl⟩
    have extend := core.insert (fun x hx => by simpa only [S,SimpleGraph.mem_neighborFinset] using hI hx)
    exact (SimpleGraph.CliqueFree.mono (by omega : k+1≤I.card+1) red) _ extend
  have off := Erdos77Rules.classicalRamsey_choose t k
  rw [Nat.add_comm t k] at off
  let cost := k.choose t*(k+t).choose t
  have spend : (t+1)*(k+cost)≤2*D := ramsey_reserve k large
  have pos : 0<t+1 := by omega
  rw [←SimpleGraph.card_neighborFinset_eq_degree]
  change S.card≤25*D
  suffices h : S.card*(t+1)≤(25*D)*(t+1) from Nat.le_of_mul_le_mul_right h pos
  by_cases room : t≤I.card
  · have terms := Nat.mul_le_mul (Nat.choose_le_choose t mk.le)
        ((Nat.sub_le (classicalRamsey (t+1) (k+1)) 1).trans off)
    have order := Erdos77Traces.maximum_trace_order G S I k t D hI cl maximal blue room
      (fun i hi => Erdos77Traces.opposite_cap G k v i I hi red blue)
    have paid : (I.card+I.card.choose t*(classicalRamsey (t+1) (k+1)-1))*(t+1)≤2*D := by
      rw [Nat.mul_comm _ (t+1)]
      exact (Nat.mul_le_mul_left (t+1) (Nat.add_le_add mk.le terms)).trans spend
    have high := Nat.div_mul_le_self (I.card*D) (t+1)
    have budget : (I.card+2)*D≤25*(t+1)*D :=
      Nat.mul_le_mul_right D (by dsimp [t]; omega)
    have charged := Nat.mul_le_mul_right (t+1) order
    rw [Nat.add_mul] at charged budget
    rw [show 25*D*(t+1)=25*(t+1)*D by ac_rfl]
    omega
  · have short : S.card<classicalRamsey (t+1) (k+1) := by
      by_contra! enough
      rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G (t+1) (k+1) S enough with
        ⟨C,hC,hit⟩ | ⟨C,_,hit⟩
      · have bound := maximal C hC hit.isClique
        rw [hit.card_eq] at bound
        omega
      · exact blue _ hit
    have coeff := Nat.choose_pos (show t≤k by dsimp [t]; omega)
    have product : (k+t).choose t≤cost := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((k+t).choose t) coeff
    have lower : S.card≤k+cost := by have h := (short.le.trans off).trans product; omega
    have bound := (Nat.mul_le_mul_left (t+1) lower).trans spend
    have two : 2*D≤25*D := Nat.mul_le_mul_right _ (by decide)
    have many : 25*D≤25*D*(t+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (25*D) pos
    rw [Nat.mul_comm S.card]
    exact (bound.trans two).trans many

theorem every_positive_successor {k : ℕ} (positive : 0<k) :
    24*diagonalRamsey (k+1)≤625*diagonalRamsey k := by
  by_cases three : 3≤k
  · apply Erdos77Overlap.ratio_from_degree k 25 (by omega) (by decide)
    intro n G _ v red blue
    exact degree_twenty_five G k three v red blue
  · have h2 : diagonalRamsey 2≤2 := Erdos77Rules.classicalRamsey_choose 1 1
    have h3 : diagonalRamsey 3≤6 := Erdos77Rules.classicalRamsey_choose 2 2
    have base := Erdos77Bounds.le_diagonalRamsey k
    have cases : k=1 ∨ k=2 := by omega
    rcases cases with rfl | rfl <;> omega

end Erdos77TraceReserve

#print axioms Erdos77TraceReserve.ramsey_reserve
#print axioms Erdos77TraceReserve.degree_twenty_five
#print axioms Erdos77TraceReserve.every_positive_successor
