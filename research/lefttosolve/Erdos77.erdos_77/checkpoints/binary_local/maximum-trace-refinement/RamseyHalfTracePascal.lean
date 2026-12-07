import RamseyHalfTraceModel
import Mathlib.Data.Nat.Choose.Vandermonde

namespace Erdos77HalfTrace

open Finset Finset.Nat

/-- Keep both the empty replacement and t-replacement summands of
Vandermonde. This estimates every face of the same labeled trace family. -/
theorem replacement_room (k j t : ℕ) (positive : 0<t) :
    1+j.choose t*k.choose t ≤ (k+j).choose j := by
  by_cases fit : t≤j
  · let f := fun i : ℕ => k.choose i * j.choose (j-i)
    have inside : ({0,t} : Finset ℕ) ⊆ range (j+1) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_range.mpr (by omega)
      · have eq := Finset.mem_singleton.mp hx
        exact Finset.mem_range.mpr (by omega)
    have count := Finset.sum_le_sum_of_subset_of_nonneg (f := f) inside (fun i _ _ => Nat.zero_le _)
    have z : f 0=1 := by simp [f]
    have term : f t=j.choose t*k.choose t := by
      change k.choose t*j.choose (j-t)=_
      rw [Nat.choose_symm fit,Nat.mul_comm]
    have first : 0∉({t} : Finset ℕ) := by simpa using (Nat.ne_of_lt positive)
    rw [Finset.sum_insert first,Finset.sum_singleton,z,term] at count
    rw [Nat.add_choose_eq,sum_antidiagonal_eq_sum_range_succ_mk]
    exact count
  · rw [Nat.choose_eq_zero_of_lt (by omega : j<t),Nat.zero_mul,Nat.add_zero]
    exact Nat.choose_pos (by omega)

theorem complete_face_profile {V W : Type*} [DecidableEq V] [DecidableEq W]
    (I : Finset V) (U : Finset W) (pin : V) (t D : ℕ)
    (positive : 0<t) (inI : pin∈I) (half : I.card=2*t)
    (budget : D≤(I.card-1).choose (t-1)*U.card.choose t) :
    ∃ B : Finset (Finset V × Finset W), B.card=2*D ∧
      (∀ p∈B, p.1⊆I ∧ p.1.card=t ∧ p.2∈U.powersetCard t) ∧
      (∀ z∈I,(B.filter (fun p => z∈p.1)).card=D) ∧
      (∀ T : Finset V,1+(B.filter (fun p => p.1⊆T)).card≤(U.card+T.card).choose T.card) := by
  obtain ⟨B,n,traces,degree,faces⟩ := exists_profile I U pin t D positive inI half budget
  refine ⟨B,n,traces,degree,?_⟩
  intro T
  exact (Nat.add_le_add_left (faces T) 1).trans (replacement_room U.card T.card t positive)

end Erdos77HalfTrace

#print axioms Erdos77HalfTrace.replacement_room
#print axioms Erdos77HalfTrace.complete_face_profile
