import RamseyTraceRatio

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

private theorem maximum_for_general_width {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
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
  obtain ⟨I,hI,cl,maxI⟩ := maximum_for_general_width G S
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

end Erdos77Traces

#print axioms Erdos77Traces.choose_tilted
#print axioms Erdos77Traces.degree_cap_of_cost
