module
prelude
public import SixSlotLedger
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Erdos41.SixSlotContraction
open scoped BigOperators

def weighted {ι : Type} {n : Nat} (w : ι → Nat) (v : Fin n → ι) : Nat :=
  ∏ i,w (v i)

def value {ι : Type} {n : Nat} (f : Fin n → ι → Int) (v : Fin n → ι) : Int :=
  ∑ i,f i (v i)

def record {ι : Type} {n : Nat} (w : ι → Nat) (f : Fin n → ι → Int)
    (t : Int) (v : Fin n → ι) : Nat := if value f v=t then weighted w v else 0

def histogram {ι : Type} [Fintype ι] [DecidableEq ι] {n : Nat} (w : ι → Nat)
    (f : Fin n → ι → Int) (t : Int) : Nat := ∑ v : Fin n → ι,record w f t v

private def split (ι : Type) : (ι × ι × ι × (Fin 3 → ι)) ≃ (Fin 6 → ι) where
  toFun p := ![p.1,p.2.1,p.2.2.1,p.2.2.2 0,p.2.2.2 1,p.2.2.2 2]
  invFun v := (v 0,v 1,v 2,![v 3,v 4,v 5])
  left_inv p := by
    obtain ⟨a,b,c,q⟩ := p
    change (a,b,c,(![q 0,q 1,q 2] : Fin 3 → ι))=(a,b,c,q)
    apply congrArg (fun h : Fin 3 → ι => (a,b,c,h))
    funext i
    fin_cases i <;> rfl
  right_inv v := by funext i; fin_cases i <;> rfl

private theorem value_split {ι : Type} (f : Fin 6 → ι → Int) (a b c : ι) (v : Fin 3 → ι) :
    value f (split ι (a,b,c,v))=f 0 a+f 1 b+f 2 c+value ![f 3,f 4,f 5] v := by
  simp [value,split,Fin.sum_univ_succ,add_assoc]

private theorem weighted_split {ι : Type} (w : ι → Nat) (a b c : ι) (v : Fin 3 → ι) :
    weighted w (split ι (a,b,c,v))=w a*w b*w c*weighted w v := by
  simp [weighted,split,Fin.prod_univ_succ,mul_assoc]

/-- Identify the first two slots, fix a third freely, and charge the remaining
three to one actual point of their ternary convolution. -/
theorem first_two {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → Nat)
    (f : Fin 6 → ι → Int) (t : Int) (K : Nat)
    (cap : ∀ u,histogram w ![f 3,f 4,f 5] u≤K) :
    (∑ v : Fin 6 → ι,if v 0=v 1 then record w f t v else 0)≤
      (∑ x,w x^2)*(∑ x,w x)*K := by
  classical
  have slice (x y : ι) :
      (∑ z : ι,∑ q : Fin 3 → ι,
        if x=y then record w f t (split ι (x,y,z,q)) else 0)≤
      if y=x then w x^2*(∑ z,w z)*K else 0 := by
    by_cases xy : x=y
    · subst y
      simp only [if_pos (Eq.refl x)]
      calc
        _ = ∑ z : ι,(w x*w x*w z)*histogram w ![f 3,f 4,f 5] (t-(f 0 x+f 1 x+f 2 z)) := by
          apply Finset.sum_congr rfl
          intro z _
          unfold histogram
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          unfold record
          rw [value_split,weighted_split]
          by_cases eq : value ![f 3,f 4,f 5] q=t-(f 0 x+f 1 x+f 2 z)
          · rw [if_pos eq,if_pos (by omega)]
          · rw [if_neg eq,if_neg (by omega),Nat.mul_zero]
        _ ≤ ∑ z : ι,(w x*w x*w z)*K :=
          Finset.sum_le_sum (fun z _ => Nat.mul_le_mul_left _ (cap _))
        _ = _ := by rw [←Finset.sum_mul,←Finset.mul_sum,pow_two]
    · simp [xy,Ne.symm xy]
  calc
    _ = ∑ x : ι,∑ y : ι,∑ z : ι,∑ q : Fin 3 → ι,
        if x=y then record w f t (split ι (x,y,z,q)) else 0 := by
      rw [←(split ι).sum_comp (fun v => if v 0=v 1 then record w f t v else 0)]
      simp only [Fintype.sum_prod_type] <;> rfl
    _ ≤ ∑ x : ι,∑ y : ι,if y=x then w x^2*(∑ z,w z)*K else 0 :=
      Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => slice x y))
    _ = _ := by simp only [Fintype.sum_ite_eq',←Finset.sum_mul]

private def pull {ι : Type} (e : Equiv.Perm (Fin 6)) : (Fin 6 → ι) ≃ (Fin 6 → ι) where
  toFun v := fun i => v (e i)
  invFun v := fun i => v (e.symm i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp

private def retag (i j : Fin 6) : Equiv.Perm (Fin 6) :=
  let e := Equiv.swap 0 i
  (Equiv.swap 1 (e j)).trans e

private theorem retag_ends : ∀ i j : Fin 6,i≠j → retag i j 0=i ∧ retag i j 1=j := by
  decide +kernel

private theorem value_pull {ι : Type} (f : Fin 6 → ι → Int) (e : Equiv.Perm (Fin 6))
    (v : Fin 6 → ι) : value f (pull e.symm v)=value (fun i => f (e i)) v := by
  calc
    _ = ∑ i,f (e i) ((pull e.symm v) (e i)) :=
      (e.sum_comp (fun i => f i ((pull e.symm v) i))).symm
    _ = _ := by simp [pull,value]

private theorem weight_pull {ι : Type} (w : ι → Nat) (e : Equiv.Perm (Fin 6))
    (v : Fin 6 → ι) : weighted w (pull e.symm v)=weighted w v :=
  e.symm.prod_comp (fun i => w (v i))

theorem contracted {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → Nat)
    (f : Fin 6 → ι → Int) (t : Int) (K : Nat)
    (cap : ∀ i j k : Fin 6,∀ u,histogram w ![f i,f j,f k] u≤K)
    (i j : Fin 6) (ne : i≠j) :
    (∑ v : Fin 6 → ι,if v i=v j then record w f t v else 0)≤
      (∑ x,w x^2)*(∑ x,w x)*K := by
  let e := retag i j
  obtain ⟨a,b⟩ := retag_ends i j ne
  have ei : e 0=i := a
  have ej : e 1=j := b
  calc
    _ = ∑ v : Fin 6 → ι,
        if (pull e.symm v) i=(pull e.symm v) j then record w f t (pull e.symm v) else 0 :=
      ((pull e.symm).sum_comp (fun v => if v i=v j then record w f t v else 0)).symm
    _ = ∑ v : Fin 6 → ι,if v 0=v 1 then record w (fun u => f (e u)) t v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      have a0 : (pull e.symm v) i=v 0 := by rw [←ei]; simp [pull]
      have b1 : (pull e.symm v) j=v 1 := by rw [←ej]; simp [pull]
      rw [a0,b1]
      simp only [record,value_pull,weight_pull]
    _ ≤ _ := first_two w (fun a => f (e a)) t K (cap _ _ _)

theorem six_distinct {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → Nat)
    (f : Fin 6 → ι → Int) (t : Int) (K : Nat)
    (cap : ∀ i j k : Fin 6,∀ u,histogram w ![f i,f j,f k] u≤K) :
    histogram w f t ≤ SixSlotLedger.distinctMass Finset.univ id (record w f t)+
      15*((∑ x,w x^2)*(∑ x,w x)*K) := by
  apply SixSlotLedger.fifteen
  intro ij h
  exact contracted w f t K cap ij.1 ij.2 (ne_of_lt (Finset.mem_filter.mp h).2)

end Erdos41.SixSlotContraction
#print axioms Erdos41.SixSlotContraction.first_two
#print axioms Erdos41.SixSlotContraction.contracted
#print axioms Erdos41.SixSlotContraction.six_distinct
