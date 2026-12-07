import RamseyMaximumTraces
import RamseyTracePower
import ErdosCellFirstMoment
import Mathlib.Data.Nat.Choose.Sum

namespace Erdos77Traces

open Finset SimpleGraph

theorem choose_tilted (a x y : ℕ) :
    (x+y).choose y * a^x ≤ (a+1)^(x+y) := by
  have term := Finset.single_le_sum
    (f := fun j : ℕ => a^j * 1^(x+y-j) * (x+y).choose j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : x<x+y+1))
  have total : (∑ j ∈ Finset.range (x+y+1), a^j * 1^(x+y-j) * (x+y).choose j) =
      (a+1)^(x+y) := by
    simpa only [Nat.cast_id] using (add_pow a 1 (x+y)).symm
  rw [total] at term
  rw [← Nat.choose_symm_add, Nat.mul_comm]
  simpa only [one_pow, mul_one] using term

/-- An explicit first-moment comparison for the whole small-trace cover. -/
theorem small_cost {k : ℕ} (hk : 256≤k) :
    k.choose (k/32) * (k+k/32).choose (k/32) < diagonalRamsey k := by
  have l := choose_tilted 31 (k-k/32) (k/32)
  rw [show k-k/32+k/32=k by omega] at l
  have b := Erdos77TracePower.trace_cost k _ _ hk l (choose_tilted 31 k (k/32))
  exact b.trans_lt (Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-2)/2) k (by omega) (by omega))

/-- The vertices in two opposite color neighborhoods avoid a monochromatic
k-clique when the entire graph avoids (k+1)-cliques in both colors. -/
theorem opposite_cap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (v i : V) (I : Finset V) (hi : i ∈ I)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    (((G.neighborFinset v) \ I).filter (fun x => ¬G.Adj i x)).card ≤ diagonalRamsey k-1 := by
  classical
  by_contra! large
  have enough : classicalRamsey k k ≤ (((G.neighborFinset v) \ I).filter (fun x => ¬G.Adj i x)).card := by
    change diagonalRamsey k ≤ _
    omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G k k _ enough with
    ⟨C,hC,hit⟩ | ⟨C,hC,hit⟩
  · exact red _ (hit.insert (fun x hx =>
      by simpa only [SimpleGraph.mem_neighborFinset] using (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hC hx)).1).1))
  · refine blue (insert i C) (hit.insert ?_)
    intro x hx
    have h := Finset.mem_filter.mp (hC hx)
    exact ⟨fun eq => (Finset.mem_sdiff.mp h.1).2 (eq ▸ hi),h.2⟩

private theorem exists_maximum {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    ∃ I ⊆ S, G.IsClique (I : Set V) ∧ ∀ J ⊆ S, G.IsClique (J : Set V) → J.card ≤ I.card := by
  classical
  let F : Finset (Finset V) := S.powerset.filter (fun J : Finset V => G.IsClique (J : Set V))
  have ne : F.Nonempty := ⟨∅, by simp [F]⟩
  obtain ⟨I,hI,maxI⟩ := Finset.exists_max_image F Finset.card ne
  have mem := Finset.mem_filter.mp hI
  refine ⟨I,Finset.mem_powerset.mp mem.1,mem.2,?_⟩
  intro J hs hc
  exact maxI _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hc⟩)

/-- A fully finite local degree consequence of the maximum-clique trace bound. -/
theorem degree_cap_of_cost {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k t q : ℕ} (kt : t≤k) (rangeK : k≤q*(t+1))
    (cost : k.choose t * (k+t).choose t ≤ diagonalRamsey k-1) (v : V)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    (G.neighborFinset v).card ≤ (q+2)*(diagonalRamsey k-1) := by
  classical
  let S := G.neighborFinset v
  let D := diagonalRamsey k-1
  obtain ⟨I,hI,cl,maxI⟩ := exists_maximum G S
  have im : I.card < k := by
    by_contra! big
    have core : G.IsNClique I.card I := ⟨cl,rfl⟩
    have h := core.insert (fun x hx => by simpa only [S,SimpleGraph.mem_neighborFinset] using hI hx)
    exact (SimpleGraph.CliqueFree.mono (by omega : k+1≤I.card+1) red) _ h
  have kR := Erdos77Bounds.le_diagonalRamsey k
  have id : I.card ≤ D := by dsimp [D]; omega
  have bound := Erdos77Rules.classicalRamsey_choose t k
  rw [Nat.add_comm t k] at bound
  have choosePos := Nat.choose_pos kt
  by_cases room : t ≤ I.card
  · have small : I.card.choose t * (classicalRamsey (t+1) (k+1)-1) ≤ D :=
      (Nat.mul_le_mul (Nat.choose_le_choose t (Nat.le_of_lt im))
        ((Nat.sub_le _ _).trans bound)).trans cost
    have numerator : I.card * D ≤ q*D*(t+1) := by
      calc
        _ ≤ (q*(t+1))*D := Nat.mul_le_mul_right _ ((Nat.le_of_lt im).trans rangeK)
        _ = _ := by ac_rfl
    have high : I.card*D/(t+1) ≤ q*D :=
      (Nat.div_le_div_right numerator).trans_eq (Nat.mul_div_cancel _ (by omega))
    have order := maximum_trace_order G S I k t D hI cl maxI blue room
      (fun i hi => opposite_cap G k v i I hi red blue)
    change S.card ≤ (q+2)*D
    rw [Nat.add_mul]
    omega
  · have small : S.card < classicalRamsey (t+1) (k+1) := by
      by_contra! enough
      rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G (t+1) (k+1) S enough with
        ⟨C,hC,hit⟩ | ⟨C,_,hit⟩
      · have cap := maxI C hC hit.isClique
        rw [hit.card_eq] at cap
        omega
      · exact blue _ hit
    have short : (k+t).choose t ≤ k.choose t * (k+t).choose t := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((k+t).choose t) choosePos
    have := ((Nat.le_of_lt small).trans bound).trans (short.trans cost)
    change S.card ≤ (q+2)*D
    rw [Nat.add_mul]
    omega

/-- At width k/32 the first-moment lower bound absorbs all small traces. -/
theorem degree_cap {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 256≤k) (v : V)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    (G.neighborFinset v).card ≤ 34*(diagonalRamsey k-1) :=
  degree_cap_of_cost G (t := k/32) (q := 32) (by omega) (by omega)
    (by have h := small_cost hk; omega) v red blue

/-- Explicit diagonal-clique instance of the dense-graph vertex-deletion
bound of Conlon, Fox and Sudakov. We use the maximum-clique argument of
Erdős and Szemerédi and keep a numerical constant and threshold. -/
theorem diagonal_successor {k : ℕ} (hk : 256≤k) :
    diagonalRamsey (k+1) ≤ 68*diagonalRamsey k := by
  classical
  by_contra! large
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_ramseyFree_of_lt
    (show 68*diagonalRamsey k < classicalRamsey (k+1) (k+1) from large)
  have base := Erdos77Bounds.le_diagonalRamsey k
  let v : Fin (68*diagonalRamsey k) := ⟨0,by omega⟩
  have redDegree := degree_cap G hk v red blue
  have blueDegree := degree_cap Gᶜ hk v blue (by simpa using red)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at redDegree blueDegree
  rw [SimpleGraph.degree_compl,Fintype.card_fin] at blueDegree
  omega

/-- An explicit multiplicative modulus for every distance in index. -/
theorem diagonal_shift {k : ℕ} (hk : 256≤k) (d : ℕ) :
    diagonalRamsey (k+d) ≤ 68^d*diagonalRamsey k := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc
      _ ≤ 68*diagonalRamsey (k+d) := diagonal_successor (by omega)
      _ ≤ 68*(68^d*diagonalRamsey k) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ac_rfl

end Erdos77Traces

#print axioms Erdos77Traces.small_cost
#print axioms Erdos77Traces.opposite_cap
#print axioms Erdos77Traces.degree_cap
#print axioms Erdos77Traces.diagonal_successor
#print axioms Erdos77Traces.diagonal_shift
#print axioms Erdos77Traces.choose_tilted
#print axioms Erdos77Traces.degree_cap_of_cost
