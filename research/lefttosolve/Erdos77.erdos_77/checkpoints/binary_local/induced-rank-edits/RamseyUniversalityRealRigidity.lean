import RamseyUniversalityFieldRank
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace Erdos77Universality

/-- Uniform error strictly below one from t times the identity forces
a real t-by-t matrix to have full rank. -/
theorem near_scaled_identity_rank {t : Nat} (P : Matrix (Fin t) (Fin t) ℝ)
    (close : ∀ i j, |P i j - (if i=j then (t:ℝ) else 0)| < 1) :
    P.rank=t := by
  have dom (i : Fin t) : ∑ j ∈ Finset.univ.erase i, ‖P i j‖ < ‖P i i‖ := by
    have tp : 0<t := Nat.zero_lt_of_lt i.isLt
    have card : ((Finset.univ.erase i).card : ℝ) = (t:ℝ)-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
        Nat.cast_sub (by omega),Nat.cast_one]
    have upper : (∑ j ∈ Finset.univ.erase i, ‖P i j‖) ≤ (t:ℝ)-1 := calc
      _ ≤ ∑ _j ∈ Finset.univ.erase i, (1:ℝ) := Finset.sum_le_sum (fun j hj => by
        have ne : i≠j := Ne.symm (Finset.ne_of_mem_erase hj)
        simpa only [if_neg ne,sub_zero,Real.norm_eq_abs] using (close i j).le)
      _ = _ := by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using card
    have closeDiag : |P i i-(t:ℝ)|<1 := by simpa only [if_pos rfl] using close i i
    have lo := (abs_lt.mp closeDiag).1
    have bigger : (t:ℝ)-1 < P i i := by linarith
    exact (upper.trans_lt bigger).trans_le (by simpa only [Real.norm_eq_abs] using le_abs_self (P i i))
  simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero (det_ne_zero_of_sum_row_lt_diag dom)

def scalarError {V : Type} (R : V → V → Bool) (M : Matrix V V ℝ) (t : Nat) (x y : V) : ℝ :=
  M x y - (if R x y then (t:ℝ) else 0)

def largeErrorGraph {V : Type} (R : V → V → Bool) (M : Matrix V V ℝ) (t : Nat) : SimpleGraph V where
  Adj x y := x≠y ∧ (1≤|scalarError R M t x y| ∨ 1≤|scalarError R M t y x|)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Each unordered threshold violation costs at least one unit of
squared error across its two directed entries. -/
theorem edge_count_le_energy {V : Type} [Fintype V] [DecidableEq V]
    (D : SimpleGraph V) [DecidableRel D.Adj] (err : V → V → ℝ)
    (cost : ∀ x y, D.Adj x y → 1≤(err x y)^2+(err y x)^2) :
    (D.edgeFinset.card : ℝ) ≤ ∑ x, ∑ y, (err x y)^2 := by
  classical
  have bound (x : V) : (D.degree x : ℝ) ≤ ∑ y, ((err x y)^2+(err y x)^2) := calc
    _ = ∑ _y ∈ D.neighborFinset x, (1:ℝ) := by simp
    _ ≤ ∑ y ∈ D.neighborFinset x, ((err x y)^2+(err y x)^2) :=
      Finset.sum_le_sum (fun y hy => cost x y (D.mem_neighborFinset.mp hy))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ =>
      add_nonneg (sq_nonneg _) (sq_nonneg _))
  have all := Finset.sum_le_sum (fun x (_ : x∈(Finset.univ : Finset V)) => bound x)
  have degrees : (∑ x, (D.degree x : ℝ)) = 2*(D.edgeFinset.card : ℝ) := by
    exact_mod_cast D.sum_degrees_eq_twice_card_edges
  have flip : (∑ x : V, ∑ y : V, (err y x)^2) = ∑ x : V, ∑ y : V, (err x y)^2 :=
    Finset.sum_comm
  simp only [Finset.sum_add_distrib] at all
  rw [degrees,flip] at all
  linarith

/-- A finite squared-error lower bound for arbitrary real rank-<t
approximants to the scaled zero-one adjacency matrix tA. -/
theorem squared_error_density {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : V → V → Bool) (M : Matrix V V ℝ) (k C d t : Nat)
    (tp : 0<t) (cp : 0<C) (slack : k+1≤C) (width : 2*t≤C) (gap : k*k<2^d)
    (low : M.rank<t) (cap : ∀ (S : List V) c L, Mono R c S L → L.length≤k) :
    (Fintype.card V : ℝ)^2 ≤ ((((2*t)*C^(2*t))^d-1 : Nat) : ℝ) *
      (2*(∑ x, ∑ y, (scalarError R M t x y)^2)+Fintype.card V) := by
  classical
  let D := largeErrorGraph R M t
  let pass := fun (z : ℝ) (b : Bool) => |z-(if b then (t:ℝ) else 0)|<1
  have blocked : ¬∃ u w : Fin t → V, ∀ i j, pass (M (u i) (w j)) (decide (i=j)) := by
    rintro ⟨u,w,test⟩
    have full := near_scaled_identity_rank (M.submatrix u w) (fun i j => by
      simpa only [pass,decide_eq_true_eq,Matrix.submatrix_apply] using test i j)
    have bound := M.rank_submatrix_le u w
    omega
  have localPass (x y : V) (ne : x≠y) (clean : ¬D.Adj x y) : pass (M x y) (R x y) := by
    exact lt_of_not_ge (fun bad => clean ⟨ne,Or.inl bad⟩)
  have count := error_graph_of_forbidden_test R M pass D k C d t tp cp slack width gap
    blocked cap localPass
  have cost : (D.edgeFinset.card : ℝ) ≤ ∑ x, ∑ y, (scalarError R M t x y)^2 := by
    apply edge_count_le_energy D (scalarError R M t)
    intro x y edge
    rcases edge.2 with hx | hy
    · have h := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (abs_nonneg _)).mpr hx
      rw [sq_abs] at h
      nlinarith [sq_nonneg (scalarError R M t y x)]
    · have h := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (abs_nonneg _)).mpr hy
      rw [sq_abs] at h
      nlinarith [sq_nonneg (scalarError R M t x y)]
  calc
    _ ≤ ((((2*t)*C^(2*t))^d-1 : Nat) : ℝ) *
          (2*(D.edgeFinset.card : ℝ)+Fintype.card V) := by exact_mod_cast count
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- In the usual normalization, each squared-entry error is measured
against the actual unscaled adjacency indicator. -/
theorem frobenius_error_density {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : V → V → Bool) (M : Matrix V V ℝ) (k C d t : Nat)
    (tp : 0<t) (cp : 0<C) (slack : k+1≤C) (width : 2*t≤C) (gap : k*k<2^d)
    (low : M.rank<t) (cap : ∀ (S : List V) c L, Mono R c S L → L.length≤k) :
    (Fintype.card V : ℝ)^2 ≤ ((((2*t)*C^(2*t))^d-1 : Nat) : ℝ) *
      (2*((t:ℝ)^2*(∑ x, ∑ y, (M x y - (if R x y then 1 else 0))^2))+Fintype.card V) := by
  let P := (t:ℝ) • M
  have rankEq : P.rank=M.rank := Matrix.rank_smul_of_mem_nonZeroDivisors M
    (mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast Nat.ne_of_gt tp))
  have scaled (x y : V) : scalarError R P t x y =
      (t:ℝ)*(M x y - (if R x y then 1 else 0)) := by
    cases e : R x y <;> simp [scalarError,P,e,mul_sub]
  have total : (∑ x, ∑ y, (scalarError R P t x y)^2) =
      (t:ℝ)^2*(∑ x, ∑ y, (M x y - (if R x y then 1 else 0))^2) := by
    simp only [scaled,mul_pow,Finset.mul_sum]
  simpa only [total] using squared_error_density R P k C d t tp cp slack width gap
    (by rw [rankEq]; exact low) cap

/-- The strict entry threshold is attained. The (s+1)-square matrix
(s+1)I-J has rank exactly s, and every entry differs from (s+1)I by one. -/
theorem scaled_identity_threshold_sharp (s : Nat) :
    ∃ M : Matrix (Fin (s+1)) (Fin (s+1)) ℝ, M.rank=s ∧
      ∀ i j, |M i j - (if i=j then ((s+1:Nat):ℝ) else 0)|=1 := by
  let M : Matrix (Fin (s+1)) (Fin (s+1)) ℝ := fun i j => (if i=j then ((s+1:Nat):ℝ) else 0)-1
  let J : Matrix (Fin (s+1)) (Fin (s+1)) ℝ := fun _ _ => 1
  have zero : M*J=0 := by
    ext i j
    simp [Matrix.mul_apply,M,J,Finset.sum_sub_distrib]
  have one : 1≤J.rank := identityCap_of_rank J 1 (fun _ => 0) (fun _ => 0) (by
    intro i j
    have eq : i=j := Subsingleton.elim _ _
    simp [J,eq])
  have upper := Matrix.rank_add_rank_le_card_of_mul_eq_zero zero
  rw [Fintype.card_fin] at upper
  let P := M.submatrix (fun i : Fin s => i.castSucc) (fun j : Fin s => j.castSucc)
  have full : P.rank=s := by
    apply (Matrix.rank_of_det_ne_zero _).trans (Fintype.card_fin s)
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    have off (j : Fin s) (hj : j∈Finset.univ.erase i) : ‖P i j‖=1 := by
      have ne : i.castSucc≠j.castSucc :=
        fun e => (Finset.ne_of_mem_erase hj) (Fin.ext (congrArg Fin.val e)).symm
      simp [P,M,Matrix.submatrix_apply,ne]
    have diag : ‖P i i‖=(s:ℝ) := by simp [P,M,Matrix.submatrix_apply,Real.norm_eq_abs]
    have smaller : (Finset.univ.erase i).card<s := by
      simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_erase_lt_of_mem (Finset.mem_univ i)
    rw [Finset.sum_congr rfl off,diag]
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using (show ((Finset.univ.erase i).card:ℝ)<s by exact_mod_cast smaller)
  have lower : P.rank≤M.rank := M.rank_submatrix_le _ _
  refine ⟨M,by omega,?_⟩
  intro i j
  by_cases eq : i=j <;> simp [M,eq]

end Erdos77Universality

#print axioms Erdos77Universality.near_scaled_identity_rank
#print axioms Erdos77Universality.edge_count_le_energy
#print axioms Erdos77Universality.squared_error_density
#print axioms Erdos77Universality.frobenius_error_density
#print axioms Erdos77Universality.scaled_identity_threshold_sharp
