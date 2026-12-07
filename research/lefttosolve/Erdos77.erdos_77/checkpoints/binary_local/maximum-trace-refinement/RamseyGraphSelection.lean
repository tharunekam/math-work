import RamseyBlockShortfall
import RamseyCenteredAlgebra
import RamseyIntegerSelection

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The physical red graph has a vertex retaining at least 17/20 of
every nonempty subset, up to L lost vertices, when the mixed moments
and degree orientation satisfy the indicated finite constraints. -/
theorem graph_subset_retention_on (d b D K L : ℕ)
    (degrees : d+b=Fintype.card V-1) (major : b≤d) (minimum : ∀ v,d≤G.degree v)
    (anchored : d*b≤(Fintype.card V-1)*D) (dense : 17*Fintype.card V≤20*d)
    (cap : ∀ u v,mixedCount G u v≤D)
    (positive : 1≤L) (radius : D+K≤L*(L-1)) (S : Finset V) (nonempty : S.Nonempty)
    (rows : ∀ u∈S,rowShortfall G D u≤K) :
    ∃ v∈S,17*S.card≤20*((G.neighborFinset v ∩ S).card+L) := by
  classical
  let n := Fintype.card V
  let s := S.card
  let a := internalDegree G S
  let T := ∑ u∈S,G.degree u
  let E := ∑ u∈S,a u
  let U := ∑ u,a u*a u
  let gap := blockShortfall G D S
  obtain ⟨u0,_⟩ := nonempty
  have npos : 0<n := Fintype.card_pos_iff.mpr ⟨u0⟩
  have dsum : s*d≤T := by
    have h := Finset.sum_le_sum (s:=S) (fun v _ => minimum v)
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using h
  have signedDegree : (d:ℤ)+(b:ℤ)=(n:ℤ)-1 := by change d+b=n-1 at degrees; omega
  have signedCap : (d:ℤ)*(b:ℤ)≤((n:ℤ)-1)*(D:ℤ) := by
    have h : (d:ℤ)*(b:ℤ)≤((n-1:ℕ):ℤ)*(D:ℤ) := by exact_mod_cast anchored
    rwa [show ((n-1:ℕ):ℤ)=(n:ℤ)-1 by omega] at h
  have raw : (U:ℤ)+(E:ℤ)+(D:ℤ)*s*s=(s:ℤ)*T+(D:ℤ)*s+gap := by
    exact_mod_cast block_moment_identity G D cap S
  have local := Erdos77Greedy.anchored_mean (n:ℤ) s d b D T (by exact_mod_cast Nat.zero_le s) (by exact_mod_cast Nat.zero_le D)
    signedDegree (by exact_mod_cast major) (by exact_mod_cast dsum) signedCap
  have block : (gap:ℤ)≤(s:ℤ)*K := by exact_mod_cast block_le_rows_on G D K S rows
  have bound := Erdos77Greedy.centered_bound (n:ℤ) s T D K gap E U (by exact_mod_cast Nat.zero_le n) raw local block
  have first : (∑ x,(a x:ℤ))=(T:ℤ) := by exact_mod_cast internal_first_moment G S
  have second : (∑ x,(a x:ℤ)*(a x:ℤ))=(U:ℤ) := by
    exact_mod_cast (show (∑ x,a x*a x)=U from rfl)
  have induced : (∑ x∈S,(a x:ℤ))=(E:ℤ) := by
    exact_mod_cast (show (∑ x∈S,a x)=E from rfl)
  let z := fun x : V => (T:ℤ)-(n:ℤ)*(a x:ℤ)
  have centered : (∑ x,z x*z x)=(n:ℤ)*n*U-(n:ℤ)*(T*T:ℤ) := by
    have h := Erdos77Greedy.center_sum (n:ℤ) T (fun x => (a x:ℤ)) first rfl
    simpa only [second] using h
  have linear : (∑ x∈S,z x)=(T:ℤ)*s-(n:ℤ)*E := by
    change (∑ x∈S,((T:ℤ)-(n:ℤ)*(a x:ℤ)))=_
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,induced]
    change (s:ℤ)*T-(n:ℤ)*E=(T:ℤ)*s-(n:ℤ)*E
    rw [mul_comm (s:ℤ) T]
  have ready : (∑ x,z x*z x)≤(S.card:ℤ)*((n:ℤ)*n*((D:ℤ)+K))+(n:ℤ)*(∑ x∈S,z x) := by
    rw [centered,linear]
    change _≤(s:ℤ)*((n:ℤ)*n*((D:ℤ)+K))+_
    rw [mul_comm (s:ℤ)]
    exact bound
  have ri : (D:ℤ)+K≤(L:ℤ)*(L-1) := by
    have h : (D:ℤ)+K≤(L:ℤ)*((L-1:ℕ):ℤ) := by exact_mod_cast radius
    rwa [show ((L-1:ℕ):ℤ)=(L:ℤ)-1 by omega] at h
  obtain ⟨v,hv,hz⟩ := Erdos77Greedy.exists_small_deviation S nonempty (n:ℤ) L ((D:ℤ)+K)
    (by exact_mod_cast npos) (by exact_mod_cast positive) ri z ready
  change (T:ℤ)-(n:ℤ)*(a v:ℤ)≤(n:ℤ)*L at hz
  have upper : T≤n*(a v+L) := by
    have h : (T:ℤ)≤(n:ℤ)*((a v:ℤ)+L) := by rw [mul_add]; omega
    exact_mod_cast h
  have chain : n*(17*s)≤n*(20*(a v+L)) := by
    calc
      _ = (17*n)*s := by ac_rfl
      _ ≤ (20*d)*s := Nat.mul_le_mul_right _ dense
      _ = 20*(s*d) := by ac_rfl
      _ ≤ 20*T := Nat.mul_le_mul_left _ dsum
      _ ≤ 20*(n*(a v+L)) := Nat.mul_le_mul_left _ upper
      _ = _ := by ac_rfl
  exact ⟨v,hv,Nat.le_of_mul_le_mul_left chain npos⟩

theorem graph_subset_retention (d b D K L : ℕ)
    (degrees : d+b=Fintype.card V-1) (major : b≤d) (minimum : ∀ v,d≤G.degree v)
    (anchored : d*b≤(Fintype.card V-1)*D) (dense : 17*Fintype.card V≤20*d)
    (cap : ∀ u v,mixedCount G u v≤D) (rows : ∀ u,rowShortfall G D u≤K)
    (positive : 1≤L) (radius : D+K≤L*(L-1)) (S : Finset V) (nonempty : S.Nonempty) :
    ∃ v∈S,17*S.card≤20*((G.neighborFinset v ∩ S).card+L) :=
  graph_subset_retention_on G d b D K L degrees major minimum anchored dense cap positive radius
    S nonempty (fun u _ => rows u)

end Erdos77Overlap

#print axioms Erdos77Overlap.graph_subset_retention_on
#print axioms Erdos77Overlap.graph_subset_retention
