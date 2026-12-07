import RamseyUniversalityRankEdits
import Mathlib.LinearAlgebra.Matrix.Rank
import RamseyDefectTuran

namespace Erdos77Universality

/-- Every identity submatrix gives a lower bound for the ordinary linear
rank. The scalars can come from any field. -/
theorem identityCap_of_rank {V K : Type} [Fintype V] [Field K] (M : Matrix V V K) :
    IdentityCap M 0 1 M.rank := by
  intro n u w entries
  have block : M.submatrix u w = (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    simpa only [Matrix.submatrix_apply,Matrix.one_apply] using entries i j
  simpa only [block,Matrix.rank_one,Fintype.card_fin] using M.rank_submatrix_le u w

/-- The same chosen blocks work simultaneously against every matrix over
any field. An approximating matrix of rank r pays at least t-r distinct
row edits in each of the q vertex-disjoint blocks. -/
theorem robust_rank_blocks {V : Type} [Fintype V] (R : V → V → Bool) (k t q : Nat)
    (kp : 0<k) (tp : 0<t) (width : 2*t≤k+1) (S : List V) (uniq : S.Nodup)
    (cap : ∀ c L, Mono R c S L → L.length≤k)
    (scale : ((k.log2+1)+(k.log2+1)*(2*t))*((k.log2+1)*2)<(k-2)/2)
    (order : 2^((k-2)/2)≤S.length) (space : 2*((2*t)*(q-1))≤S.length) :
    ∃ e : Fin q → Fin (2*t) → V, (∀ j i, e j i∈S) ∧
      (∀ j i l, i≠l → e j i≠e j l) ∧ (∀ j l, j≠l → ∀ u v, e j u≠e l v) ∧
      (∀ j (a b : Fin t), R (e j (leftHalf a)) (e j (rightHalf b)) = decide (a=b)) ∧
      ∀ (K : Type) [Field K] (M : Matrix V V K), ∀ j, ∃ bad : List (Fin t),
        bad.Nodup ∧ t-M.rank≤bad.length ∧ ∀ a ∈ bad, ∃ b : Fin t,
          M (e j (leftHalf a)) (e j (rightHalf b)) ≠
            if R (e j (leftHalf a)) (e j (rightHalf b)) then 1 else 0 := by
  obtain ⟨e,inside,inj,disjoint,matched,forallM⟩ := robust_identity_blocks R k t q kp tp
    width S uniq cap scale order space
  exact ⟨e,inside,inj,disjoint,matched,fun K _ M => forallM K M 0 1 M.rank (identityCap_of_rank M)⟩


/-- Independent sets in a graph covering the failed entry tests have size
below the universality threshold. Turán's theorem converts this into a
lower bound on the number of unordered failures. -/
theorem error_graph_of_forbidden_test {V A : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : V → V → Bool) (M : V → V → A) (passes : A → Bool → Prop)
    (D : SimpleGraph V) [DecidableRel D.Adj] (k C d t : Nat)
    (tp : 0<t) (cp : 0<C) (slack : k+1≤C) (width : 2*t≤C) (gap : k*k<2^d)
    (forbidden : ¬∃ u w : Fin t → V, ∀ i j, passes (M (u i) (w j)) (decide (i=j)))
    (cap : ∀ (S : List V) c L, Mono R c S L → L.length≤k)
    (agree : ∀ x y, x≠y → ¬D.Adj x y → passes (M x y) (R x y)) :
    (Fintype.card V)^2 ≤ (((2*t)*C^(2*t))^d-1)*(2*D.edgeFinset.card+Fintype.card V) := by
  classical
  obtain ⟨S,hS⟩ := D.exists_isNIndepSet_indepNum
  have localAgree (x : V) (hx : x∈S.toList) (y : V) (hy : y∈S.toList) (ne : x≠y) :
      passes (M x y) (R x y) :=
    agree x y ne (hS.isIndepSet (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy) ne)
  have short := forbidden_test_set_small R M passes k C d t tp cp slack width gap forbidden
    S.toList S.nodup_toList (cap S.toList) localAgree
  rw [Finset.length_toList,hS.card_eq] at short
  exact (Erdos77WeightedCells.independence_edge_bound D).trans
    (Nat.mul_le_mul_right _ (by omega))

/-- Any graph covering the discrepant off-diagonal entries of a
rank-<t matrix over a field satisfies the exact finite edit bound. -/
theorem error_graph_density {V K : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Field K]
    (R : V → V → Bool) (M : Matrix V V K) (D : SimpleGraph V) [DecidableRel D.Adj]
    (k C d t : Nat) (tp : 0<t) (cp : 0<C) (slack : k+1≤C) (width : 2*t≤C)
    (gap : k*k<2^d) (low : M.rank<t)
    (cap : ∀ (S : List V) c L, Mono R c S L → L.length≤k)
    (agree : ∀ x y, x≠y → ¬D.Adj x y → M x y = if R x y then 1 else 0) :
    (Fintype.card V)^2 ≤ (((2*t)*C^(2*t))^d-1)*(2*D.edgeFinset.card+Fintype.card V) := by
  apply error_graph_of_forbidden_test R M (fun z b => z=if b then 1 else 0)
    D k C d t tp cp slack width gap _ cap agree
  rintro ⟨u,w,test⟩
  have h := identityCap_of_rank M t u w (by
    intro i j
    simpa only [decide_eq_true_eq] using test i j)
  omega

end Erdos77Universality

#print axioms Erdos77Universality.identityCap_of_rank
#print axioms Erdos77Universality.robust_rank_blocks
#print axioms Erdos77Universality.error_graph_density
#print axioms Erdos77Universality.error_graph_of_forbidden_test
