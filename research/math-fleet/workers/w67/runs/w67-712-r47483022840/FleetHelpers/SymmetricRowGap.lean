import FleetHelpers.OddRowGap

namespace FleetHelpers.SymmetricRowGap

open Finset FleetHelpers.OddRowGap

private theorem row_base {ι : Type*} (I : Finset ι) (d : ι → ℕ) (r : ℕ)
    (cap : ∀ i∈I,d i≤r) (odd : (∑ i∈I,d i)%2=1) :
    r≤∑ i∈I,weight r (d i) := by
  classical
  obtain ⟨i,hi,pos⟩ : ∃ i∈I,0<d i := by
    by_contra! z
    have zero : (∑ i∈I,d i)=0 := Finset.sum_eq_zero fun j hj => by have h := z j hj; omega
    rw [zero] at odd
    omega
  have h : r≤weight r (d i) := by simpa using lower r (d i) 0 (by omega) (by simpa using cap i hi)
  exact h.trans (Finset.single_le_sum (fun j _ => Nat.zero_le (weight r (d j))) hi)

private theorem pair_le {ι : Type*} [DecidableEq ι] (I : Finset ι) (w : ι → ℕ)
    {i j : ι} (hi : i∈I) (hj : j∈I) (ne : i≠j) :
    w i+w j≤∑ t∈I,w t := by
  have sub : ({i,j} : Finset ι) ⊆ I := by simpa using And.intro hi hj
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := w) sub (fun _ _ _ => Nat.zero_le _)
  simpa [ne] using h

private theorem interior_row {ι : Type*} (I : Finset ι) (d : ι → ℕ) (r : ℕ)
    (rank : r%2=1) (cap : ∀ j∈I,d j≤r) (odd : (∑ j∈I,d j)%2=1)
    {i : ι} (hi : i∈I) (mid : 1<d i ∧ d i<r) :
    3*r≤(∑ j∈I,weight r (d j))+6 := by
  classical
  by_cases more : ∃ j∈I,j≠i ∧ 0<d j
  · obtain ⟨j,hj,ne,pos⟩ := more
    have j0 : r≤weight r (d j) := by simpa using lower r (d j) 0 (by omega) (by simpa using cap j hj)
    have i1 := lower r (d i) 1 (by omega) (by omega)
    have both := pair_le I (fun x => weight r (d x)) hi hj ne.symm
    omega
  · have solo : (∑ j∈I,d j)=d i := Finset.sum_eq_single i
      (fun j hj ne => by by_contra! positive; exact more ⟨j,hj,ne,by omega⟩)
      (fun missing => (missing hi).elim)
    rw [solo] at odd
    have i2 := lower r (d i) 2 (by omega) (by omega)
    have part := Finset.single_le_sum (s := I) (f := fun j => weight r (d j))
      (fun j _ => Nat.zero_le _) hi
    omega

/-- The symmetric integer deficiency table on r+3 vertices has an integral
global gap. A non-endpoint value charges both of its incident rows. -/
theorem symmetric_gap {ι : Type*} (I : Finset ι) (d : ι → ι → ℕ) (e : ι → ℕ) (E r : ℕ)
    (rank : r%6=1) (large : 7≤r) (size : I.card=r+3)
    (symm : ∀ i∈I,∀ j∈I,d i j=d j i) (diag : ∀ i∈I,d i i=0)
    (cap : ∀ i∈I,∀ j∈I,d i j≤r) (edge_sum : (∑ i∈I,e i)=3*E)
    (count : ∀ i∈I,2*e i+(∑ j∈I,d i j)=r*(r+2)) :
    I.card*r+2*r≤∑ i∈I,∑ j∈I,weight r (d i j) := by
  classical
  let v := fun i => ∑ j∈I,weight r (d i j)
  have mod2 : r*(r+2)%2=1 := by
    rw [Nat.mul_mod,show r%2=1 by omega,show (r+2)%2=1 by omega]
  have par (i) (hi : i∈I) : (∑ j∈I,d i j)%2=1 := by have z := count i hi; omega
  have ordinary (i) (hi : i∈I) : r≤v i := row_base I (d i) r (cap i hi) (par i hi)
  have accounting : (∑ i∈I,(v i-r))+I.card*r=∑ i∈I,v i := calc
    _ = ∑ i∈I,((v i-r)+r) := by simp [Finset.sum_add_distrib,nsmul_eq_mul]
    _ = _ := Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (ordinary i hi)
  change I.card*r+2*r≤∑ i∈I,v i
  by_cases interior : ∃ i∈I,∃ j∈I,1<d i j ∧ d i j<r
  · obtain ⟨i,hi,j,hj,h⟩ := interior
    have ne : i≠j := by rintro rfl; have z := diag i hi; omega
    have other : 1<d j i ∧ d j i<r := by rw [← symm i hi j hj]; exact h
    have first : 3*r≤v i+6 := interior_row I (d i) r (by omega) (cap i hi) (par i hi) hj h
    have second : 3*r≤v j+6 := interior_row I (d j) r (by omega) (cap j hj) (par j hj) hi other
    have both := pair_le I (fun x => v x-r) hi hj ne
    omega
  · obtain ⟨i,hi,bad⟩ := bad_deletion I e r E rank size edge_sum
    have gap : 3*r≤v i+6 := row_gap I (d i) r (e i) rank (cap i hi) (count i hi) bad
    let P := I.filter fun j => d i j≠0
    have single (j) (hj : j∈I) : weight r (d i j) = if d i j=0 then 0 else r := by
      have c := cap i hi j hj
      have h : ¬(1<d i j ∧ d i j<r) := fun x => interior ⟨i,hi,j,hj,x⟩
      obtain z|one|full : d i j=0 ∨ d i j=1 ∨ d i j=r := by omega
      · simp [z,weight]
      · simp [one,weight]
      · simp [full,weight,show r≠0 by omega]
    have mult : v i=P.card*r := calc
      _ = ∑ j∈I,(if d i j=0 then 0 else r) := Finset.sum_congr rfl single
      _ = ∑ _j∈P,r := by simp [P,Finset.sum_filter]
      _ = _ := by simp [nsmul_eq_mul]
    have big : 3≤P.card := by
      by_contra! small
      have h := Nat.mul_le_mul_right r (show P.card≤2 by omega)
      omega
    have bigV := Nat.mul_le_mul_right r big
    have inc := Finset.single_le_sum (s := I) (f := fun j => v j-r) (fun _ _ => Nat.zero_le _) hi
    omega

end FleetHelpers.SymmetricRowGap
