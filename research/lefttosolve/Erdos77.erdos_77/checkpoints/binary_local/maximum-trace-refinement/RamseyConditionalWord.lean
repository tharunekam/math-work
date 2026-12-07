import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos77Scheduling

open Finset

/-- Deterministic finite conditional expectations for a single common
choice sequence and arbitrarily many nonnegative multiplicative scores. -/
theorem exists_word {P F : Type*} (A : Finset P) (faces : Finset F)
    (gain : P → F → ℕ) (length : ℕ) (weight : F → ℕ) (threshold : ℕ)
    (room : (∑ f∈faces,weight f*(∑ p∈A,gain p f)^length) < A.card^length*threshold) :
    ∃ xs : List P, xs.length=length ∧ (∀ x∈xs,x∈A) ∧
      (∑ f∈faces,weight f*(xs.map (fun p => gain p f)).prod)<threshold := by
  classical
  induction length generalizing weight with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    simpa using room
  | succ d ih =>
    let score := fun p => ∑ f∈faces,(weight f*gain p f)*(∑ a∈A,gain a f)^d
    have total : (∑ p∈A,score p)=∑ f∈faces,weight f*(∑ p∈A,gain p f)^(d+1) := by
      unfold score
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      calc
        _ = ∑ p∈A,(weight f*(∑ a∈A,gain a f)^d)*gain p f := by
          apply Finset.sum_congr rfl
          intro p _
          ac_rfl
        _ = (weight f*(∑ a∈A,gain a f)^d)*(∑ p∈A,gain p f) := (Finset.mul_sum ..).symm
        _ = _ := by rw [pow_succ,Nat.mul_assoc]
    have pick : ∃ p∈A,score p<A.card^d*threshold := by
      by_contra none
      have lo (p : P) (hp : p∈A) : A.card^d*threshold≤score p :=
        Nat.le_of_not_gt (fun h => none ⟨p,hp,h⟩)
      have all := Finset.sum_le_sum lo
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,total] at all
      have eq : A.card*(A.card^d*threshold)=A.card^(d+1)*threshold := by
        rw [pow_succ]; ac_rfl
      rw [eq] at all
      exact (Nat.not_lt_of_ge all) room
    obtain ⟨p,hp,good⟩ := pick
    obtain ⟨xs,hn,inside,small⟩ := ih (fun f => weight f*gain p f) good
    refine ⟨p::xs,by simp [hn],?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with eq|mem
      · simpa only [eq] using hp
      · exact inside x mem
    · have eq : (∑ f∈faces,weight f*((p::xs).map (fun a => gain a f)).prod) =
          ∑ f∈faces,(weight f*gain p f)*(xs.map (fun a => gain a f)).prod := by
        apply Finset.sum_congr rfl
        intro f _
        simp only [List.map_cons,List.prod_cons,Nat.mul_assoc]
      rwa [eq]

end Erdos77Scheduling

#print axioms Erdos77Scheduling.exists_word
