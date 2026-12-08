import Mathlib

namespace Erdos77PaleySeventeen

def sign (i j : Fin 17) : ℤ :=
  if i=j then 0 else if ([(1:ℕ),2,4,8,9,13,15,16]).contains ((j.val+17-i.val)%17) then 1 else -1

theorem column_sum (j : Fin 17) : ∑ i : Fin 17,sign i j=0 :=
  (by decide +kernel : ∀ j : Fin 17, ∑ i : Fin 17,sign i j=0) j

theorem gram (j l : Fin 17) :
    ∑ i : Fin 17,sign i j*sign i l=(if j=l then 16 else -1) :=
  (by decide +kernel : ∀ j l : Fin 17,
    ∑ i : Fin 17,sign i j*sign i l=(if j=l then 16 else -1)) j l

def profile (S : Finset (Fin 17)) (i : Fin 17) : ℤ := ∑ j ∈ S,sign i j

theorem profile_total (S : Finset (Fin 17)) : ∑ i : Fin 17,profile S i=0 := by
  unfold profile
  rw [Finset.sum_comm]
  simp only [column_sum,Finset.sum_const_zero]

theorem profile_energy (S : Finset (Fin 17)) :
    ∑ i : Fin 17,(profile S i)^2=(S.card:ℤ)*(17-S.card) := by
  classical
  calc
    _ = ∑ i : Fin 17,∑ j ∈ S,∑ l ∈ S,sign i j*sign i l := by
      simp only [profile,pow_two,Finset.sum_mul,Finset.mul_sum]
    _ = ∑ j ∈ S,∑ l ∈ S,∑ i : Fin 17,sign i j*sign i l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j ∈ S,∑ l ∈ S,((if j=l then (17:ℤ) else 0)-1) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      rw [gram]
      split <;> decide
    _ = (S.card:ℤ)*(17-S.card) := by
      simp [Finset.sum_sub_distrib]

theorem signed_sum_le (S : Finset (Fin 17)) : ∑ i ∈ S,profile S i ≤ 17 := by
  classical
  let x (i : Fin 17) : ℤ := (if i∈S then 17 else 0)-(S.card:ℤ)
  let y := profile S
  have hx (i : Fin 17) : x i*x i =
      (if i∈S then 289-34*(S.card:ℤ) else 0)+(S.card:ℤ)^2 := by
    by_cases hi : i∈S <;> simp [x,hi] <;> ring
  have hxy (i : Fin 17) : x i*y i =
      (if i∈S then 17*y i else 0)-(S.card:ℤ)*y i := by
    by_cases hi : i∈S <;> simp [x,hi] <;> ring
  have hpoint (i : Fin 17) : (x i-4*y i)^2 =
      x i*x i-8*(x i*y i)+16*(y i)^2 := by ring
  have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 17)))
    (fun i _ => sq_nonneg (x i-4*y i))
  simp_rw [hpoint] at h
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at h
  simp_rw [hx,hxy] at h
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at h
  simp [y,profile_total,profile_energy,←Finset.mul_sum] at h
  nlinarith [sq_nonneg (2*(S.card:ℤ)-17)]

def gain (S : Finset (Fin 17)) : ℤ := (∑ i ∈ S,profile S i)/2

theorem gain_le_eight (S : Finset (Fin 17)) : gain S ≤ 8 := by
  have h := signed_sum_le S
  unfold gain
  omega

theorem gain_attained : gain {0,1,2,4,6,8,9,10}=8 := by decide +kernel

end Erdos77PaleySeventeen
#print axioms Erdos77PaleySeventeen.column_sum
#print axioms Erdos77PaleySeventeen.gram
#print axioms Erdos77PaleySeventeen.profile_total
#print axioms Erdos77PaleySeventeen.profile_energy
#print axioms Erdos77PaleySeventeen.signed_sum_le
#print axioms Erdos77PaleySeventeen.gain_le_eight
#print axioms Erdos77PaleySeventeen.gain_attained
