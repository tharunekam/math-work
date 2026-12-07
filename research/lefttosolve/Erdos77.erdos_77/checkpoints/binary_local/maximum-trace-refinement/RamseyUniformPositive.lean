import RamseyTraceRatio
import RamseyOverlapArithmetic
import RamseyAllTraceCore

/-! A single-compilation proof of the uniform bound for the canonical
diagonal Ramsey number. The graph arguments extend the two checked
maximum-clique and arithmetic prerequisites. -/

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

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A common red/blue neighborhood avoids both k-cliques: the red pole
extends every red clique, and the blue pole every blue one. -/
theorem mixed_column (k : ℕ) (v i : V) (red : G.CliqueFree (k+1))
    (blue : Gᶜ.CliqueFree (k+1)) :
    ((G.neighborFinset v).filter (fun x => Gᶜ.Adj x i)).card ≤ diagonalRamsey k-1 := by
  classical
  by_contra! excess
  have enough : classicalRamsey k k ≤ ((G.neighborFinset v).filter (fun x => Gᶜ.Adj x i)).card := by
    change diagonalRamsey k ≤ _
    omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G k k _ enough with
    ⟨C,sub,hit⟩ | ⟨C,sub,hit⟩
  · exact red _ (hit.insert (fun x hx =>
      by simpa only [SimpleGraph.mem_neighborFinset] using (Finset.mem_filter.mp (sub hx)).1))
  · exact blue _ (hit.insert (fun x hx => ((Finset.mem_filter.mp (sub hx)).2).symm))

/-- At a maximum red-degree vertex, double count blue edges out of its
red neighborhood. The column indexed by the vertex itself is empty. -/
theorem max_degree_mixed_product (k : ℕ) (v : V) (maximal : ∀ x, G.degree x≤G.degree v)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    G.degree v * Gᶜ.degree v ≤ (Fintype.card V-1)*(diagonalRamsey k-1) := by
  classical
  let T := (Finset.univ : Finset V).erase v
  have lo (x : V) (hx : x ∈ G.neighborFinset v) :
      Gᶜ.degree v ≤ (T.filter (fun i => Gᶜ.Adj x i)).card := by
    have eq : T.filter (fun i => Gᶜ.Adj x i) = Gᶜ.neighborFinset x := by
      ext i
      simp only [T,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,
        SimpleGraph.mem_neighborFinset]
      constructor
      · exact And.right
      · intro edge
        refine ⟨?_,edge⟩
        rintro rfl
        apply edge.2
        apply SimpleGraph.Adj.symm
        simpa only [SimpleGraph.mem_neighborFinset] using hx
    rw [eq,SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.degree_compl,SimpleGraph.degree_compl]
    have bound := maximal x
    omega
  have hi (i : V) (_ : i ∈ T) :
      ((G.neighborFinset v).filter (fun x => Gᶜ.Adj x i)).card ≤ diagonalRamsey k-1 :=
    mixed_column G k v i red blue
  have count := Finset.card_nsmul_le_card_nsmul (r := fun x i : V => Gᶜ.Adj x i)
    (s := G.neighborFinset v) (t := T) (m := Gᶜ.degree v) (n := diagonalRamsey k-1) lo hi
  simpa only [T,nsmul_eq_mul,Nat.cast_id,SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ] using count

/-- A common cap q(R_k−1) on both color degrees now yields q²/(q−1)
instead of summing the two degree caps. -/
theorem order_of_two_degree_caps (k q : ℕ) (hk : 2≤k) (one : 1≤q) (v0 : V)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1))
    (rCap : ∀ v, G.degree v≤q*(diagonalRamsey k-1))
    (bCap : ∀ v, Gᶜ.degree v≤q*(diagonalRamsey k-1)) :
    (q-1)*(Fintype.card V-1) ≤ q*q*(diagonalRamsey k-1) := by
  classical
  obtain ⟨v,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun x : V => G.degree x) ⟨v0,Finset.mem_univ _⟩
  have prod := max_degree_mixed_product G k v (fun x => maximal x (Finset.mem_univ _)) red blue
  have rg := G.degree_lt_card_verts v
  have add : G.degree v+Gᶜ.degree v=Fintype.card V-1 := by
    rw [SimpleGraph.degree_compl]
    omega
  have base := Erdos77Bounds.le_diagonalRamsey k
  exact improve _ _ q _ _ (by omega) one add (rCap v) (bCap v) prod

end Erdos77Overlap

#print axioms Erdos77Overlap.mixed_column
#print axioms Erdos77Overlap.max_degree_mixed_product
#print axioms Erdos77Overlap.order_of_two_degree_caps

namespace Erdos77Overlap

open SimpleGraph

/-- Convert a uniform one-color degree cap at every diagonal (k+1)-avoider
into a two-sided overlap bound for the actual diagonal Ramsey number. -/
theorem ratio_from_degree (k q : ℕ) (hk : 2≤k) (hq : 2≤q)
    (caps : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n),
      G.CliqueFree (k+1) → Gᶜ.CliqueFree (k+1) → G.degree v ≤ q*(diagonalRamsey k-1)) :
    (q-1)*diagonalRamsey (k+1) ≤ q*q*diagonalRamsey k := by
  classical
  have base := Erdos77Bounds.le_diagonalRamsey k
  have top := Erdos77Bounds.le_diagonalRamsey (k+1)
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_critical_graph (show 0<k+1 by omega)
  let v0 : Fin (diagonalRamsey (k+1)-1) := ⟨0,by omega⟩
  have both := order_of_two_degree_caps G k q hk (by omega) v0 red blue
    (fun v => caps _ G v red blue) (fun v => caps _ Gᶜ v blue (by simpa using red))
  rw [Fintype.card_fin] at both
  exact critical_ratio _ _ q (by omega) (by omega) hq (by simpa only [Nat.sub_sub] using both)

/-- With the original width k/32 at k≥256, the uniform cap 34 gives the
stronger exact rational multiplier 1156/33. -/
theorem diagonal_1156_over_33 {k : ℕ} (big : 256≤k) :
    33*diagonalRamsey (k+1) ≤ 1156*diagonalRamsey k := by
  apply ratio_from_degree k 34 (by omega) (by decide)
  intro n G inst v red blue
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using Erdos77Traces.degree_cap G big v red blue

end Erdos77Overlap

#print axioms Erdos77Overlap.ratio_from_degree
#print axioms Erdos77Overlap.diagonal_1156_over_33

namespace Erdos77AllTrace

open SimpleGraph

private theorem choose_fast {n t : ℕ} (size : t≤n) :
    n.choose t=(n-t+1).ascFactorial t/t.factorial := by
  have h := Nat.choose_eq_asc_factorial_div_factorial (n-t) t
  rwa [Nat.sub_add_cancel size] at h

/-- Six endpoint computations cover every index below the first complete
analytic block. Only descending-length products of at most four factors
are needed to evaluate the binomial coefficients. -/
theorem small_indices (k : ℕ) (small : k<125) :
    k.choose (k/25)*(k+k/25).choose (k/25)≤2^((k-2)/2) := by
  have segment (t l u : ℕ) (lo : l≤k) (hi : k≤u) (quot : k/25=t)
      (bound : u.choose t*(u+t).choose t ≤ 2^((l-2)/2)) :
      k.choose (k/25)*(k+k/25).choose (k/25)≤2^((k-2)/2) := by
    rw [quot]
    exact (Nat.mul_le_mul (Nat.choose_le_choose t hi) (Nat.choose_le_choose t (by omega))).trans
      (bound.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  by_cases a : k<25
  · have zero : k/25=0 := by omega
    simp only [zero,Nat.choose_zero_right,Nat.one_mul]
    exact Nat.pow_pos (by decide)
  by_cases b : k<40
  · apply segment 1 25 39 (by omega) (by omega) (by omega)
    rw [choose_fast (by decide : 1≤39),choose_fast (by decide : 1≤39+1)]
    decide
  by_cases c : k<50
  · apply segment 1 40 49 (by omega) (by omega) (by omega)
    rw [choose_fast (by decide : 1≤49),choose_fast (by decide : 1≤49+1)]
    decide
  by_cases d : k<75
  · apply segment 2 50 74 (by omega) (by omega) (by omega)
    rw [choose_fast (by decide : 2≤74),choose_fast (by decide : 2≤74+2)]
    decide
  by_cases e : k<100
  · apply segment 3 75 99 (by omega) (by omega) (by omega)
    rw [choose_fast (by decide : 3≤99),choose_fast (by decide : 3≤99+3)]
    decide
  apply segment 4 100 124 (by omega) (by omega) (by omega)
  rw [choose_fast (by decide : 4≤124),choose_fast (by decide : 4≤124+4)]
  decide

theorem uniform_cost (k : ℕ) :
    k.choose (k/25)*(k+k/25).choose (k/25)≤2^((k-2)/2) := by
  by_cases small : k<125
  · exact small_indices k small
  have l := Erdos77Traces.choose_tilted 24 (k-k/25) (k/25)
  rw [show k-k/25+k/25=k by omega] at l
  exact cost_after_five_blocks k _ _ (by omega) l (Erdos77Traces.choose_tilted 25 k (k/25))

theorem uniform_degree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2≤k) (v : V)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    G.degree v≤27*(diagonalRamsey k-1) := by
  classical
  have cost : k.choose (k/25)*(k+k/25).choose (k/25)≤diagonalRamsey k-1 := by
    by_cases four : 4≤k
    · have low := Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-2)/2) k (by omega) (by omega)
      have upper := uniform_cost k
      omega
    · have zero : k/25=0 := by omega
      simp only [zero,Nat.choose_zero_right,Nat.one_mul]
      have lower := Erdos77Bounds.le_diagonalRamsey k
      omega
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using
    Erdos77Traces.degree_cap_of_cost G (q:=25) (t:=k/25) (by omega) (by omega) cost v red blue

/-- A single explicit multiplier bounds every positive consecutive
diagonal Ramsey ratio. Both Ramsey numbers are the pinned physical definitions. -/
theorem every_positive_successor {k : ℕ} (positive : 0<k) :
    26*diagonalRamsey (k+1)≤729*diagonalRamsey k := by
  by_cases two : 2≤k
  · apply Erdos77Overlap.ratio_from_degree k 27 two (by decide)
    intro n G _ v red blue
    exact uniform_degree G two v red blue
  · have key : k=1 := by omega
    subst k
    have upper : diagonalRamsey (1+1)≤2 := Erdos77Rules.classicalRamsey_choose 1 1
    have lower := Erdos77Bounds.le_diagonalRamsey 1
    omega

end Erdos77AllTrace

#print axioms Erdos77AllTrace.small_indices
#print axioms Erdos77AllTrace.uniform_cost
#print axioms Erdos77AllTrace.uniform_degree
#print axioms Erdos77AllTrace.every_positive_successor
