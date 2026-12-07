import RamseyInternalMoments

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def pairShortfall (D : ℕ) (u v : V) : ℕ :=
  if u=v then 0 else D-mixedCount G u v

def rowShortfall (D : ℕ) (u : V) : ℕ := ∑ v,pairShortfall G D u v
def blockShortfall (D : ℕ) (S : Finset V) : ℕ := ∑ u∈S,∑ v∈S,pairShortfall G D u v

private theorem pair_total (D : ℕ) (cap : ∀ u v,mixedCount G u v≤D) (u v : V) :
    mixedCount G u v+pairShortfall G D u v = if u=v then 0 else D := by
  classical
  by_cases same : u=v
  · subst v
    have t := mixed_partition G u u
    simp only [Finset.inter_self,SimpleGraph.card_neighborFinset_eq_degree,if_neg G.irrefl,
      Nat.add_zero] at t
    rw [pairShortfall,if_pos rfl,Nat.add_zero]
    omega
  · rw [pairShortfall,if_neg same]
    have := cap u v
    omega

private theorem off_diagonal_row (D : ℕ) (S : Finset V) (u : V) (hu : u∈S) :
    (∑ v∈S,if u=v then 0 else D) = (S.card-1)*D := by
  classical
  let f := fun v : V => if u=v then 0 else D
  have off (v : V) (hv : v∈S.erase u) : f v=D := if_neg (Finset.mem_erase.mp hv).1.symm
  change (∑ v∈S,f v)=_
  rw [← Finset.sum_erase_add _ _ hu,show f u=0 from if_pos rfl,Nat.add_zero,
    Finset.sum_congr rfl off]
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_erase_of_mem hu]

/-- The cap accounts for every off-diagonal entry in a principal block. -/
theorem mixed_block_total (D : ℕ) (cap : ∀ u v,mixedCount G u v≤D) (S : Finset V) :
    (∑ u∈S,∑ v∈S,mixedCount G u v)+blockShortfall G D S=S.card*(S.card-1)*D := by
  classical
  change _+(∑ u∈S,∑ v∈S,pairShortfall G D u v)=_
  calc
    _ = ∑ u∈S,∑ v∈S,(mixedCount G u v+pairShortfall G D u v) := by
      simp only [Finset.sum_add_distrib]
    _ = ∑ _u∈S,(S.card-1)*D := by
      apply Finset.sum_congr rfl
      intro u hu
      simp_rw [pair_total G D cap]
      exact off_diagonal_row D S u hu
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_assoc]

/-- The row deficit plus the blue degrees of all red neighbors exhaust
the off-diagonal mixed cap. -/
theorem row_incidence_balance (D : ℕ) (cap : ∀ u v,mixedCount G u v≤D) (u : V) :
    rowShortfall G D u+(∑ x∈G.neighborFinset u,Gᶜ.degree x)=(Fintype.card V-1)*D := by
  classical
  have swap (v : V) : mixedCount G u v=internalDegree Gᶜ (G.neighborFinset u) v := by
    rw [mixedCount,internalDegree,Finset.inter_comm]
  have count : (∑ v,mixedCount G u v)=∑ x∈G.neighborFinset u,Gᶜ.degree x := by
    simp_rw [swap]
    exact internal_first_moment Gᶜ _
  rw [←count,Nat.add_comm]
  change (∑ v,mixedCount G u v)+(∑ v,pairShortfall G D u v)=_
  rw [←Finset.sum_add_distrib]
  simp_rw [pair_total G D cap]
  simpa only [Finset.card_univ] using off_diagonal_row D Finset.univ u (Finset.mem_univ u)

theorem block_le_rows_on (D K : ℕ) (S : Finset V) (rows : ∀ u∈S,rowShortfall G D u≤K) :
    blockShortfall G D S≤S.card*K := by
  classical
  have entry (u : V) : (∑ v∈S,pairShortfall G D u v)≤rowShortfall G D u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
  have total := Finset.sum_le_sum (s:=S) (fun u hu => (entry u).trans (rows u hu))
  simpa only [blockShortfall,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using total

theorem block_le_rows (D K : ℕ) (rows : ∀ u,rowShortfall G D u≤K) (S : Finset V) :
    blockShortfall G D S≤S.card*K :=
  block_le_rows_on G D K S (fun u _ => rows u)

/-- Exact localized two-walk identity in terms of the deficits from
a common upper bound on the opposite-color intersections. -/
theorem block_moment_identity (D : ℕ) (cap : ∀ u v,mixedCount G u v≤D) (S : Finset V) :
    (∑ x,internalDegree G S x*internalDegree G S x) + (∑ u∈S,internalDegree G S u) +
      D*S.card*S.card =
      S.card*(∑ u∈S,G.degree u)+D*S.card+blockShortfall G D S := by
  classical
  have moment := internal_moment_identity G S
  have block := mixed_block_total G D cap S
  have count : S.card*(S.card-1)*D+D*S.card=D*S.card*S.card := by
    cases h : S.card with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_sub_one]
      rw [show D*(j+1)*(j+1)=(j+1)*(j+1)*D by ac_rfl,Nat.mul_succ (j+1) j,Nat.add_mul]
      ac_rfl
  omega

end Erdos77Overlap

#print axioms Erdos77Overlap.mixed_block_total
#print axioms Erdos77Overlap.row_incidence_balance
#print axioms Erdos77Overlap.block_le_rows_on
#print axioms Erdos77Overlap.block_le_rows
#print axioms Erdos77Overlap.block_moment_identity
