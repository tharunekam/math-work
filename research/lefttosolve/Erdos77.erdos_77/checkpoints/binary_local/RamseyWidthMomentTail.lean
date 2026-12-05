import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

namespace Erdos77Modular

/-- A set of at most q^e/2 summands of size at most (W/q)^e
contributes at most half of W^e, entirely over the naturals. -/
private theorem half_sum {ι : Type} (S : Finset ι) (w : ι→ℕ)
    (q W e : ℕ) (pos : 0<q) (count : 2*S.card≤q^e)
    (cap : ∀i∈S,q*w i≤W) : 2*(∑i∈S,w i^e)≤W^e := by
  apply Nat.le_of_mul_le_mul_left (c:=q^e) _ (Nat.pow_pos pos)
  calc
    q^e*(2*(∑i∈S,w i^e))=2*(∑i∈S,(q*w i)^e) := by simp only [Nat.mul_pow,←Finset.mul_sum];ring
    _ ≤ 2*(∑_i∈S,W^e) := Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun i hi => Nat.pow_le_pow_left (cap i hi) e))
    _ = (2*S.card)*W^e := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.mul_assoc]
      simp
    _ ≤ q^e*W^e := Nat.mul_le_mul_right _ count

/-- A single additional upper-tail quantile improves the exponent of
the pair-budget moment estimate. The two constants are inclusive and
the distinguished maximum can have all the parent's weight. -/
theorem quantile_moment {n : ℕ} (w : Fin n→ℕ) (W j e : ℕ) (pos : 0<j)
    (each : ∀i,w i≤W) (pairs : ∀i u,i≠u → w i+w u≤W)
    (arity : 2*n≤j^e)
    (tail : 2*(Finset.univ.filter (fun i=>W<j*w i)).card≤2^e) :
    (∑i,w i^(e+1))≤W^(e+1) := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨top,_,maximum⟩:=Finset.exists_max_image Finset.univ w ⟨0,Finset.mem_univ _⟩
    let rest:Finset (Fin (n+1)):=Finset.univ.erase top
    let p (i : Fin (n+1)):=j*w i≤W
    let light:=rest.filter p
    let heavy:=rest.filter (fun i => ¬p i)
    have capL : 2*light.card≤j^e := by
      have h : light.card≤n+1:=by simpa only [Fintype.card_fin] using Finset.card_le_univ light
      exact (Nat.mul_le_mul_left _ h).trans arity
    have subH : heavy⊆Finset.univ.filter (fun i => W<j*w i) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2⟩
    have capH : 2*heavy.card≤2^e := (Nat.mul_le_mul_left _ (Finset.card_le_card subH)).trans tail
    have left:=half_sum light w j W e pos capL (fun _ hi => (Finset.mem_filter.mp hi).2)
    have right:=half_sum heavy w 2 W e (by decide) capH (by
      intro i hi
      have inside:i∈rest:=(Finset.mem_filter.mp hi).1
      have pair:=pairs i top (Finset.mem_erase.mp inside).1
      have peak:=maximum i (Finset.mem_univ _)
      omega)
    have split:(∑i∈light,w i^e)+(∑i∈heavy,w i^e)=∑i∈rest,w i^e :=
      Finset.sum_filter_add_sum_filter_not rest p (fun i=>w i^e)
    have lowerMoment:(∑i∈rest,w i^e)≤W^e := by omega
    have away (i) (inside:i∈rest) : w i≤W-w top := by
      have bound:=pairs i top (Finset.mem_erase.mp inside).1
      omega
    have step:(∑i∈rest,w i^(e+1))≤(W-w top)*(∑i∈rest,w i^e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      rw [Nat.pow_succ,Nat.mul_comm (w i^e)]
      exact Nat.mul_le_mul_right _ (away i hi)
    have topBound:w top^(e+1)≤w top*W^e := by
      rw [Nat.pow_succ,Nat.mul_comm (w top^e)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (each top) e)
    calc
      (∑i,w i^(e+1))=(∑i∈rest,w i^(e+1))+w top^(e+1) :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ top)).symm
      _ ≤ (W-w top)*(∑i∈rest,w i^e)+w top*W^e := Nat.add_le_add step topBound
      _ ≤ (W-w top)*W^e+w top*W^e := Nat.add_le_add_right (Nat.mul_le_mul_left _ lowerMoment) _
      _ = W^(e+1) := by rw [←Nat.add_mul,Nat.sub_add_cancel (each top),Nat.pow_succ,Nat.mul_comm]

end Erdos77Modular

#print axioms Erdos77Modular.quantile_moment
