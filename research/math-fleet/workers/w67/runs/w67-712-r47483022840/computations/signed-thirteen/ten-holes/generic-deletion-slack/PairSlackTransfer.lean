import FleetHelpers.PairDeficitMatrix

namespace FleetHelpers.PairSlackTransfer
open Finset
open scoped BigOperators
open FleetHelpers.PairDeficitMatrix

theorem lowerDeletion {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℤ)
    (rank : (Fintype.card ι : ℤ)=n) (B F : ℤ) (d : ι → ℤ) (cut : ι → ι → ℤ)
    (symmetric : ∀ i j,cut i j=cut j i)
    (bounded : ∀ i j,i≠j → cut i j≤B)
    (local : ∀ i, ∑ j ∈ univ.erase i,cut i j=(n-4)*d i)
    (global : ∑ i,d i=(n-3)*F) (i : ι) :
    (n-3)*(n-4)*F-(n-1)*(n-2)*B≤2*(n-4)*d i := by
  classical
  let t := fun a b => if a=b then 0 else B-cut a b
  have sym (a b : ι) : t a b=t b a := by
    by_cases eq : a=b
    · subst b; rfl
    · simp only [t,if_neg eq,if_neg (Ne.symm eq),symmetric b a]
  have positive (a b : ι) : 0≤t a b := by
    by_cases eq : a=b
    · simp [t,eq]
    · have h := bounded a b eq; simp [t,eq]; omega
  have noLoop (a : ι) : t a a=0 := by simp [t]
  have row (a : ι) : ∑ b,t a b=(n-1)*B-(n-4)*d a := by
    calc
      _ = ∑ b ∈ univ.erase a,t a b := by
        simpa [noLoop] using (sum_erase_add (univ : Finset ι) (fun b => t a b) (mem_univ a)).symm
      _ = ∑ b ∈ univ.erase a,(B-cut a b) := by
        apply sum_congr rfl
        intro b hb
        exact if_neg (Ne.symm (mem_erase.mp hb).1)
      _ = (n-1)*B-(n-4)*d a := by
        rw [sum_sub_distrib,local a,sum_const,nsmul_eq_mul]
        have hc := card_erase_of_mem (s:=univ) (mem_univ a)
        have pos : 0<Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
        simp only [card_univ] at hc
        rw [hc,Int.natCast_sub (by omega : 1≤Fintype.card ι),rank]
        rfl
  have all : ∑ a,∑ b,t a b=n*(n-1)*B-(n-4)*(n-3)*F := by
    simp_rw [row]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,←mul_sum,global,card_univ,rank]
    ring
  have result := doubleRowLE t sym positive noLoop i
  rw [row,all] at result
  linarith only [result]

theorem thirteen (F B child : ℤ)
    (restriction : (13-3)*(13-4)*F-(13-1)*(13-2)*B≤2*(13-4)*child)
    (score : F=161) (limit : B=93) : 123≤child := by omega

#print axioms lowerDeletion
#print axioms thirteen
end FleetHelpers.PairSlackTransfer
