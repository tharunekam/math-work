module
public import RamseySpencerCriticalRank
public import RamseyPivotFinite
public import RamseyAlterationCriterion

public section

namespace Erdos77PivotReserve

open Erdos77RamseyEntropy Erdos77CriticalFieldRank Erdos77FactorRigidity

private theorem order_of_test (k n : ℕ) (hk : 2≤k) (cert : test k n=true) :
    n<SimpleGraph.diagonalRamsey k := by
  have q : 11*(2*(binomialViaFalling k 2*binomialViaFalling n (k-2)+1))≤4*2^(binomialViaFalling k 2) :=
    of_decide_eq_true cert
  simp only [binomialViaFalling_eq] at q
  let E := k.choose 2
  let c := n.choose (k-2)
  have q' : 11*(2*(E*c)+2)≤4*2^E := by change 11*(2*(E*c+1))≤4*2^E at q; omega
  have real_q : (11:ℝ)*(2*((E*c:ℕ):ℝ)+2)≤4*(2:ℝ)^E := by exact_mod_cast q'
  have up : Real.exp 1≤11/4 := by linarith [Real.exp_one_lt_d9]
  have pos : (0:ℝ)≤2*((E*c:ℕ):ℝ)+2 := by positivity
  have h : Real.exp 1*(2*((E*c:ℕ):ℝ)+2)≤(2:ℝ)^E :=
    (mul_le_mul_of_nonneg_right up pos).trans (by linarith only [real_q])
  exact (ProbMethodCombinatorics.lt_ramseyNumber_of_local_lemma n k hk h).trans_le
    (Erdos77Spencer.donor_le_diagonal k)

private theorem easy_offset {k : ℕ} (hk : 216≤k) (easy : 246≤k ∨ k%2=1) : spencerFirstBad k=k/2 := by
  unfold spencerFirstBad spencerOffset
  rw [if_neg (show ¬(k=4 ∨ k=6) by omega),
      if_neg (show ¬((k%2=0 ∧ k≤244) ∨ (k%2=1 ∧ k≤15)) by omega),Nat.sub_zero]

/-- At every k≥216 a maximum-order avoiding graph forces rank at least
floor(k/2), over every field. The diagonal entries are arbitrary. -/
theorem critical_rank_from_216 {K : Type} [Field K] (k : ℕ) (hk : 216≤k)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (M : Matrix (Fin (SimpleGraph.diagonalRamsey k-1)) (Fin (SimpleGraph.diagonalRamsey k-1)) K)
    (fit : ∀ x y,x≠y → M x y=if G.Adj x y then 1 else 0) : k/2≤M.rank := by
  by_cases easy : 246≤k ∨ k%2=1
  · simpa only [easy_offset hk easy] using
      Erdos77Spencer.critical_matrix_rank_exact k (by omega) G red blue M fit
  let t := k/2-1
  let S := (Finset.univ : Finset (Fin (SimpleGraph.diagonalRamsey k-1))).toList
  have tt := rank_window_cases ⟨(k-216)/2,by omega⟩
  have eq : 216+2*((k-216)/2)=k := by omega
  change test (216+2*((k-216)/2)) _=true at tt
  rw [eq] at tt
  have size := Nat.le_sub_one_of_lt (order_of_test k (pivot k t+1) (by omega) tt)
  have len : S.length=SimpleGraph.diagonalRamsey k-1 := by
    simp only [S,Finset.length_toList,Finset.card_univ,Fintype.card_fin]
  have sym : ∀ x y,decide (G.Adj x y)=decide (G.Adj y x) := fun x y => decide_eq_decide.mpr (G.adj_comm x y)
  have capped := exact_order (fun x y => decide (G.Adj x y)) sym (fun x y => M x y) M.rank (k-1)
    (Erdos77OrdinaryRank.factor_of_rank M) S (Finset.nodup_toList _)
    (fun c T h => Nat.le_sub_one_of_lt (cliqueFree_avoids_lists G red blue S c T h))
    (fun x _ y _ ne => by simpa only [decide_eq_true_eq] using fit x y ne)
  change S.length≤pivot k M.rank at capped
  rw [len] at capped
  have h := rank_forced k (SimpleGraph.diagonalRamsey k-1) t M.rank (by omega) capped
  dsimp [t] at h
  omega

/-- From k=230 onward, every deficient rank/error split forces more than
N(2^s−1)/2 erroneous unordered pairs on the actual Ramsey-critical graph. -/
theorem critical_edits_from_230 {K : Type} [Field K] (k : ℕ) (hk : 230≤k)
    (G : SimpleGraph (Fin (SimpleGraph.diagonalRamsey k-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (M : Matrix (Fin (SimpleGraph.diagonalRamsey k-1)) (Fin (SimpleGraph.diagonalRamsey k-1)) K)
    (s : ℕ) (gap : M.rank+s<k/2) :
    (SimpleGraph.diagonalRamsey k-1)*2^s <
      2*errorCount (fun x y => decide (G.Adj x y)) (fun x y => M x y) Finset.univ.toList+
      (SimpleGraph.diagonalRamsey k-1) := by
  by_cases easy : 246≤k ∨ k%2=1
  · apply Erdos77Spencer.critical_matrix_edits_exact k (by omega) G red blue M s
    simpa only [easy_offset (show 216≤k by omega) easy] using gap
  let t := k/2-1
  let S := (Finset.univ : Finset (Fin (SimpleGraph.diagonalRamsey k-1))).toList
  have tt := edit_window_cases ⟨(k-230)/2,by omega⟩
  have eq : 230+2*((k-230)/2)=k := by omega
  change test (230+2*((k-230)/2)) _=true at tt
  rw [eq] at tt
  have size := Nat.le_sub_one_of_lt (order_of_test k (reserve k t+1) (by omega) tt)
  have len : S.length=SimpleGraph.diagonalRamsey k-1 := by
    simp only [S,Finset.length_toList,Finset.card_univ,Fintype.card_fin]
  have sym : ∀ x y,decide (G.Adj x y)=decide (G.Adj y x) := fun x y => decide_eq_decide.mpr (G.adj_comm x y)
  have density := any_field_edit_density (fun x y => decide (G.Adj x y)) sym (fun x y => M x y)
    M.rank (k-1) (Erdos77OrdinaryRank.factor_of_rank M) S
    (fun c T h => Nat.le_sub_one_of_lt (cliqueFree_avoids_lists G red blue S c T h))
  have h := edit_forced k S.length t M.rank s
    (errorCount (fun x y => decide (G.Adj x y)) (fun x y => M x y) S)
    (by omega) (by dsimp [t]; omega) density
  simpa only [len] using h

end Erdos77PivotReserve

#print axioms Erdos77PivotReserve.critical_rank_from_216
#print axioms Erdos77PivotReserve.critical_edits_from_230
