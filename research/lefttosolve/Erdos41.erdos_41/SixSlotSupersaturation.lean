module
prelude
public import SixSlotContraction
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos41.SixSlotSupersaturation
open scoped BigOperators
open SixSlotContraction

/-- Put weighted objects in an actual finite collection of bins. The pair
comparison on the right counts all ordered pairs using the same bin. -/
theorem bin_cauchy {α : Type} [Fintype α] (v : α → Int) (w : α → Nat)
    (bins : Finset Int) (covered : ∀ x,v x∈bins) :
    (∑ x,w x)^2≤bins.card*(∑ x,∑ y,if v x=v y then w x*w y else 0) := by
  classical
  let H (t : Int) := ∑ x : α,if v x=t then w x else 0
  have mass : (∑ t ∈ bins,H t)=∑ x,w x := by
    unfold H
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ => by simp [covered x])
  have square (t : Int) : (H t)^2=∑ x : α,∑ y : α,
      if v x=t ∧ v y=t then w x*w y else 0 := by
    rw [pow_two]
    unfold H
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases ex : v x=t <;> by_cases ey : v y=t <;> simp [ex,ey]
  have collect : (∑ t ∈ bins,(H t)^2)=∑ x : α,∑ y : α,if v x=v y then w x*w y else 0 := calc
    _ = ∑ t ∈ bins,∑ x : α,∑ y : α,if v x=t ∧ v y=t then w x*w y else 0 :=
      Finset.sum_congr rfl (fun t _ => square t)
    _ = ∑ x : α,∑ y : α,∑ t ∈ bins,if v x=t ∧ v y=t then w x*w y else 0 := by
      rw [Finset.sum_comm (s:=bins)]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases same : v x=v y
      · simp [same,covered y]
      · have no (t : Int) : ¬(v x=t ∧ v y=t) := fun h => same (h.1.trans h.2.symm)
        simp [no,same]
  have cs : (∑ t ∈ bins,H t)^2≤bins.card*∑ t ∈ bins,(H t)^2 := sq_sum_le_card_mul_sum_sq
  simpa only [mass,collect] using cs

private def triple (ι : Type) : (ι × ι × ι) ≃ (Fin 3 → ι) where
  toFun p := ![p.1,p.2.1,p.2.2]
  invFun v := (v 0,v 1,v 2)
  left_inv p := by obtain ⟨a,b,c⟩ := p; rfl
  right_inv v := by funext i; fin_cases i <;> rfl

private def join (ι : Type) : ((Fin 3 → ι) × (Fin 3 → ι)) ≃ (Fin 6 → ι) where
  toFun p := ![p.1 0,p.1 1,p.1 2,p.2 0,p.2 1,p.2 2]
  invFun v := (![v 0,v 1,v 2],![v 3,v 4,v 5])
  left_inv p := by
    obtain ⟨a,b⟩ := p
    apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv v := by funext i; fin_cases i <;> rfl

def balance {ι : Type} (x : ι → Int) : Fin 6 → ι → Int :=
  ![x,x,x,fun z => -(x z),fun z => -(x z),fun z => -(x z)]

def tripleSum {ι : Type} (x : ι → Int) (a : Fin 3 → ι) : Int := x (a 0)+x (a 1)+x (a 2)

private theorem triple_mass {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → Nat) :
    (∑ a : Fin 3 → ι,weighted w a)=(∑ i,w i)^3 := by
  classical
  calc
    _ = ∑ a : ι,∑ b : ι,∑ c : ι,w a*(w b*w c) := by
      rw [←(triple ι).sum_comp (weighted w)]
      simp [Fintype.sum_prod_type,weighted,triple,Fin.prod_univ_succ]
    _ = _ := by simp_rw [←Finset.mul_sum,←Finset.sum_mul]; ring

private theorem pair_histogram {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : ι → Int) (w : ι → Nat) :
    histogram w (balance x) 0=∑ a : Fin 3 → ι,∑ b : Fin 3 → ι,
      if tripleSum x a=tripleSum x b then weighted w a*weighted w b else 0 := by
  classical
  unfold histogram
  rw [←(join ι).sum_comp (record w (balance x) 0),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have total : value (balance x) (join ι (a,b))=tripleSum x a-tripleSum x b := by
    simp [value,balance,join,tripleSum,Fin.sum_univ_succ] <;> omega
  have mass : weighted w (join ι (a,b))=weighted w a*weighted w b := by
    simp [weighted,join,Fin.prod_univ_succ,mul_assoc]
  simp only [record,total,sub_eq_zero,mass]

/-- The finite weighted Cauchy lower bound and all fifteen marked-slot
corrections, with the true signed sum slots and finite support of the physical sums. -/
theorem ordered {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → Int) (w : ι → Nat)
    (bins : Finset Int) (covered : ∀ a : Fin 3 → ι,tripleSum x a∈bins) (K : Nat)
    (cap : ∀ i j k : Fin 6,∀ u,histogram w ![balance x i,balance x j,balance x k] u≤K) :
    (∑ i,w i)^6≤bins.card*(SixSlotLedger.distinctMass Finset.univ id (record w (balance x) 0)+
      15*((∑ i,w i^2)*(∑ i,w i)*K)) := by
  have lower := bin_cauchy (tripleSum x) (weighted w) bins covered
  rw [triple_mass,←pair_histogram,←pow_mul] at lower
  exact lower.trans (Nat.mul_le_mul_left _ (six_distinct w (balance x) 0 K cap))

end Erdos41.SixSlotSupersaturation
#print axioms Erdos41.SixSlotSupersaturation.bin_cauchy
#print axioms Erdos41.SixSlotSupersaturation.ordered
