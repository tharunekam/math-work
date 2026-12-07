import Mathlib

namespace FleetHelpers.OddRowGap

def weight (r d : ℕ) := d * (r+1-d)

/-- Concavity of the integer row contribution on a truncated interval. -/
theorem lower (r d k : ℕ) (lo : k+1≤d) (hi : d+k≤r) :
    (k+1)*r ≤ weight r d+k*(k+1) := by
  have left : (k : ℤ)+1 ≤ d := by exact_mod_cast lo
  have right : (d : ℤ)+k ≤ r := by exact_mod_cast hi
  have product := mul_nonneg (show 0 ≤ (d : ℤ)-(k+1) by linarith)
    (show 0 ≤ (r : ℤ)-d-k by linarith)
  have cast : ((weight r d : ℕ) : ℤ) = (d : ℤ)*(r+1-d) := by
    unfold weight
    rw [Nat.cast_mul,Nat.cast_sub (by omega : d≤r+1),Nat.cast_add,Nat.cast_one]
  have eq : ((k : ℤ)+1)*r ≤ ((weight r d : ℕ) : ℤ)+k*(k+1) := by
    rw [cast]
    nlinarith only [product]
  exact_mod_cast eq

theorem list_base (r : ℕ) (xs : List ℕ) (range : ∀ x∈xs,1≤x ∧ x≤r)
    (odd : xs.sum % 2 = 1) : r ≤ (xs.map (weight r)).sum := by
  cases xs with
  | nil => simp at odd
  | cons a tail =>
    obtain ⟨ha,ar⟩ := range a (by simp)
    have first := lower r a 0 (by omega) (by omega)
    simp only [List.map_cons,List.sum_cons]
    simp at first
    omega

/-- At a rank congruent to one modulo six, a row in the wrong residue incurs
a loss of at least 2(r-3) beyond its ordinary lower bound r. -/
theorem list_gap (r : ℕ) (xs : List ℕ) (rank : r%6=1)
    (range : ∀ x∈xs,1≤x ∧ x≤r) (odd : xs.sum%2=1) (bad : xs.sum%3≠1) :
    3*r ≤ (xs.map (weight r)).sum+6 := by
  cases xs with
  | nil => simp at odd
  | cons a rest =>
    obtain ⟨ha,ar⟩ := range a (by simp)
    have a0 : r≤weight r a := by simpa using lower r a 0 (by omega) (by omega)
    cases rest with
    | nil =>
      simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at odd bad
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      have cap := lower r a 2 (by omega) (by omega)
      omega
    | cons b tail =>
      obtain ⟨hb,br⟩ := range b (by simp)
      have b0 : r≤weight r b := by simpa using lower r b 0 (by omega) (by omega)
      cases tail with
      | nil =>
        simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at odd bad
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
        by_cases mid : 2≤a ∧ a+1≤r
        · have cap := lower r a 1 (by omega) (by omega)
          omega
        · have cap := lower r b 1 (by omega) (by omega)
          omega
      | cons c tail =>
        obtain ⟨hc,cr⟩ := range c (by simp)
        have c0 : r≤weight r c := by simpa using lower r c 0 (by omega) (by omega)
        simp only [List.map_cons,List.sum_cons]
        omega

/-- Every physical order-(r+3) sample has an order-(r+2) deletion whose
edge count differs from one modulo three. -/
theorem bad_deletion {ι : Type*} (I : Finset ι) (e : ι → ℕ) (r E : ℕ)
    (rank : r%6=1) (size : I.card=r+3) (total : ∑ i∈I,e i=3*E) :
    ∃ i∈I,e i%3≠1 := by
  classical
  by_contra! all
  have point (i) (hi : i∈I) : e i=3*(e i/3)+1 := by have z := all i hi; omega
  have sum : (∑ i∈I,e i)=3*(∑ i∈I,e i/3)+I.card := calc
    _ = ∑ i∈I,(3*(e i/3)+1) := Finset.sum_congr rfl point
    _ = _ := by simp [Finset.sum_add_distrib,Finset.mul_sum]
  omega

theorem wrong_row (r e D : ℕ) (rank : r%6=1) (count : 2*e+D=r*(r+2)) (bad : e%3≠1) :
    D%2=1 ∧ D%3≠1 := by
  have evenMod : r*(r+2)%2=1 := by
    rw [Nat.mul_mod,show r%2=1 by omega,show (r+2)%2=1 by omega]
  have threeMod : r*(r+2)%3=0 := by
    rw [Nat.mul_mod,show r%3=1 by omega,show (r+2)%3=0 by omega]
  omega

private theorem list_of_rows {ι : Type*} (I : Finset ι) (d : ι → ℕ) (r : ℕ) :
    ∃ xs : List ℕ, (∀ x∈xs, 0<x ∧ ∃ i∈I,d i=x) ∧
      xs.sum=(∑ i∈I,d i) ∧ (xs.map (weight r)).sum=(∑ i∈I,weight r (d i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨xs,mem,total,weighted⟩ := ih
    by_cases z : d i=0
    · refine ⟨xs,?_,?_,?_⟩
      · intro x hx
        obtain ⟨pos,j,hj,val⟩ := mem x hx
        exact ⟨pos,j,Finset.mem_insert_of_mem hj,val⟩
      · simpa [hi,z] using total
      · simpa [hi,z,weight] using weighted
    · refine ⟨d i::xs,?_,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with eq | tail
        · subst x
          exact ⟨by omega,i,Finset.mem_insert_self _ _,rfl⟩
        · obtain ⟨pos,j,hj,val⟩ := mem x tail
          exact ⟨pos,j,Finset.mem_insert_of_mem hj,val⟩
      · simp [hi,total]
      · simp [hi,weighted]

theorem row_gap {ι : Type*} (I : Finset ι) (d : ι → ℕ) (r e : ℕ)
    (rank : r%6=1) (range : ∀ i∈I,d i≤r)
    (count : 2*e+(∑ i∈I,d i)=r*(r+2)) (bad : e%3≠1) :
    3*r ≤ (∑ i∈I,weight r (d i))+6 := by
  obtain ⟨xs,mem,total,weighted⟩ := list_of_rows I d r
  obtain ⟨par,res⟩ := wrong_row _ _ _ rank count bad
  rw [← total] at par res
  rw [← weighted]
  apply list_gap r xs rank _ par res
  intro x hx
  obtain ⟨pos,i,hi,rfl⟩ := mem x hx
  exact ⟨pos,range i hi⟩

theorem add_one_strict_row {ι : Type*} (I : Finset ι) (v : ι → ℕ) (r : ℕ)
    (ordinary : ∀ i∈I,r≤v i) (strict : ∃ i∈I,3*r≤v i+6) :
    I.card*r+2*r ≤ (∑ i∈I,v i)+6 := by
  classical
  obtain ⟨i,hi,gap⟩ := strict
  have rest : (I.erase i).card*r ≤ ∑ j∈I.erase i,v j := calc
    _ = ∑ _j∈I.erase i,r := by simp
    _ ≤ _ := Finset.sum_le_sum fun j hj => ordinary j (Finset.mem_of_mem_erase hj)
  have card : (I.erase i).card+1=I.card := by
    rw [Finset.card_erase_of_mem hi]
    have pos := Finset.card_pos.mpr ⟨i,hi⟩
    omega
  have sizes := congrArg (fun k : ℕ => k*r) card
  simp only [Nat.add_mul,Nat.one_mul] at sizes
  have sums := Finset.sum_erase_add I v hi
  omega

end FleetHelpers.OddRowGap
