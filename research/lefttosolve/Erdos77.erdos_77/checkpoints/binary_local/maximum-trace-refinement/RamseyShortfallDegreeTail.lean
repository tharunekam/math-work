import RamseyBlockShortfall

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Rewrite the mixed row shortfall by recording how far each red neighbor
falls below a common upper bound on blue degree. -/
theorem row_degree_transfer (D beta : ℕ) (cap : ∀ u v,mixedCount G u v≤D)
    (ceiling : ∀ x,Gᶜ.degree x≤beta) (u : V) :
    rowShortfall G D u+G.degree u*beta=(Fintype.card V-1)*D+
      ∑ x∈G.neighborFinset u,(beta-Gᶜ.degree x) := by
  classical
  have bal := row_incidence_balance G D cap u
  have complement : (∑ x∈G.neighborFinset u,Gᶜ.degree x)+(∑ x∈G.neighborFinset u,(beta-Gᶜ.degree x)) =
      G.degree u*beta := by
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _x∈G.neighborFinset u,beta := by
        apply Finset.sum_congr rfl
        intro x _
        have := ceiling x
        omega
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,SimpleGraph.card_neighborFinset_eq_degree]
  omega

/-- The number of red neighbors with blue degree more than t below beta
controls the shortfall of the whole row. -/
theorem row_degree_tail (D beta t : ℕ) (cap : ∀ u v,mixedCount G u v≤D)
    (ceiling : ∀ x,Gᶜ.degree x≤beta) (u : V) :
    rowShortfall G D u+G.degree u*beta≤(Fintype.card V-1)*D+G.degree u*t+
      ((G.neighborFinset u).filter (fun x => t<beta-Gᶜ.degree x)).card*(beta-t) := by
  classical
  let P := fun x : V => t<beta-Gᶜ.degree x
  have point (x : V) : beta-Gᶜ.degree x≤t+(if P x then beta-t else 0) := by
    by_cases h : P x
    · rw [if_pos h]
      omega
    · rw [if_neg h]
      dsimp [P] at h
      omega
  have count : (∑ x∈G.neighborFinset u,if P x then beta-t else 0) =
      ((G.neighborFinset u).filter P).card*(beta-t) := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
  have local := Finset.sum_le_sum (s:=G.neighborFinset u) (fun x _ => point x)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,SimpleGraph.card_neighborFinset_eq_degree,count] at local
  rw [row_degree_transfer G D beta cap ceiling u]
  change _ ≤ _+_+((G.neighborFinset u).filter P).card*(beta-t)
  omega

/-- If beta is the last integer on the low branch of the degree-product
constraint, the common rounding loss in the transfer is less than N-1. -/
theorem sharp_ceiling_tail (D beta t : ℕ) (cap : ∀ u v,mixedCount G u v≤D)
    (ceiling : ∀ x,Gᶜ.degree x≤beta)
    (nextExcluded : (Fintype.card V-1)*D<(beta+1)*((Fintype.card V-1)-(beta+1))) (u : V) :
    rowShortfall G D u < (Fintype.card V-1)+G.degree u*t+
      ((G.neighborFinset u).filter (fun x => t<beta-Gᶜ.degree x)).card*(beta-t) := by
  classical
  let m := Fintype.card V-1
  have low : m-beta≤G.degree u := by
    have h := ceiling u
    rw [SimpleGraph.degree_compl] at h
    dsimp [m]
    omega
  have one : (beta+1)*(m-(beta+1))≤G.degree u*beta+m := by
    rw [Nat.add_mul,Nat.one_mul]
    have prod : beta*(m-(beta+1))≤G.degree u*beta := by
      rw [Nat.mul_comm beta]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have slack : m*D<G.degree u*beta+m := Nat.lt_of_lt_of_le nextExcluded one
  have bound := row_degree_tail G D beta t cap ceiling u
  change rowShortfall G D u+G.degree u*beta≤m*D+_+_ at bound
  change rowShortfall G D u<m+_+_
  omega

end Erdos77Overlap

#print axioms Erdos77Overlap.row_degree_transfer
#print axioms Erdos77Overlap.row_degree_tail
#print axioms Erdos77Overlap.sharp_ceiling_tail
