import FleetHelpers.OddSimplexAverage

namespace FleetHelpers.SimplexResidueHost
open Finset FleetHelpers.OddSimplexFaces
variable {V : Type*} [DecidableEq V]

/-- Sum an arbitrary face weight over all marked simplices inside an actual finite host. -/
theorem weighted (X : Finset V) (j m : ℕ) (hjm : j≤m) (w : Finset V → ℕ) :
    (∑ Q∈X.powersetCard m,∑ e∈Q.powersetCard j,w e) =
      (X.card-j).choose (m-j)*(∑ e∈X.powersetCard j,w e) := by
  classical
  have row (Q : Finset V) (hq : Q∈X.powersetCard m) :
      Q.powersetCard j = (X.powersetCard j).filter (· ⊆ Q) := by
    ext e
    simp only [mem_powersetCard,mem_filter]
    exact ⟨fun h => ⟨⟨h.1.trans (mem_powersetCard.mp hq).1,h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩
  calc
    _ = ∑ Q∈X.powersetCard m,∑ e∈X.powersetCard j,if e⊆Q then w e else 0 := by
      apply sum_congr rfl
      intro Q hQ
      rw [row Q hQ,Finset.sum_filter]
    _ = _ := by
      rw [sum_comm,Finset.mul_sum]
      apply sum_congr rfl
      intro e he
      obtain ⟨inside,size⟩ := mem_powersetCard.mp he
      rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,card_filter_powersetCard_subset e X m inside
        (by simpa only [size] using hjm),size]

theorem charge {ι : Type*} (I : Finset ι) (a : ι → ℕ) {r c : ℕ}
    (cap : ∀ i∈I,a i≤r) (excess : c≤∑ i∈I,a i) :
    c*r ≤ ∑ i∈I, (c*a i+a i*(r-a i)) := by
  classical
  by_cases big : ∃ i∈I,c≤a i
  · obtain ⟨i,hi,large⟩ := big
    have small:=cap i hi
    have d : r-a i+a i=r := Nat.sub_add_cancel small
    calc
      c*r = c*a i+c*(r-a i) := by rw [← Nat.mul_add,Nat.add_sub_of_le small]
      _ ≤ c*a i+a i*(r-a i) := Nat.add_le_add_left (Nat.mul_le_mul_right _ large) _
      _ ≤ _ := Finset.single_le_sum (f:=fun j => c*a j+a j*(r-a j)) (fun _ _ => Nat.zero_le _) hi
  · calc
      c*r ≤ (∑ i∈I,a i)*r := Nat.mul_le_mul_right _ excess
      _ = ∑ i∈I,a i*r := Finset.sum_mul
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have sm := cap i hi
        have lo : a i≤c := by by_contra! contra; exact big ⟨i,hi,contra.le⟩
        have aux := Nat.mul_le_mul_right (a i) lo
        calc
          a i*r = a i*a i+a i*(r-a i) := by rw [← Nat.mul_add,Nat.add_sub_of_le sm]
          _ ≤ _ := Nat.add_le_add_right aux _

/-- A divisibility obstruction for the complete simplex inside an (r+t)-vertex set. -/
theorem local_bound (F : Finset (Finset V)) (r t c : ℕ) (X : Finset V) (size : X.card=r+t)
    (ht : 0<t) (safe : ¬F.ContainsCompleteHypergraph r (r+1))
    (hc : c≤(r*((r+t).choose (r+1)))%t) :
    c*r ≤ ∑ Q∈X.powersetCard (r+1),
      (c*(r-(edgesOn F r Q).card)+(edgesOn F r Q).card*(r-(edgesOn F r Q).card)) := by
  classical
  let I := X.powersetCard (r+1)
  let i := fun Q : Finset V => (edgesOn F r Q).card
  let a := fun Q : Finset V => r-i Q
  have cap (Q : Finset V) (hq : Q∈I) : i Q≤r := degree_cap F r Q (mem_powersetCard.mp hq).2 safe
  have row (Q : Finset V) : (∑ e∈Q.powersetCard r,if e∈F then 1 else 0)=i Q := by
    dsimp [i,edgesOn]
    rw [← sum_filter]
    simp
  have inc := weighted X r (r+1) (by omega) (fun e => if e∈F then 1 else 0)
  simp only [row,size, Nat.add_sub_cancel_left,show r+1-r=1 by omega,Nat.choose_one_right] at inc
  have total : (∑ Q∈I,a Q)+t*i X = r*((r+t).choose (r+1)) := by
    rw [← inc,← sum_add_distrib]
    calc
      _ = ∑ _Q∈I,r := by
        apply sum_congr rfl
        intro Q hQ
        exact Nat.sub_add_cancel (cap Q hQ)
      _ = _ := by simp [I,size,Nat.mul_comm]
  have rem := congrArg (fun v : ℕ => v%t) total
  have lower : c≤∑ Q∈I,a Q := by
    have e : (∑ Q∈I,a Q)%t=(r*((r+t).choose (r+1)))%t := by simpa [Nat.add_mod] using rem
    rw [← e] at hc
    exact hc.trans (Nat.mod_le _ _)
  have b := charge I a (fun Q _ => Nat.sub_le _ _) lower
  apply b.trans_eq
  apply sum_congr rfl
  intro Q hQ
  change c*(r-i Q)+(r-i Q)*(r-(r-i Q))=c*(r-i Q)+i Q*(r-i Q)
  rw [Nat.sub_sub_self (cap Q hQ),Nat.mul_comm (r-i Q)]
end FleetHelpers.SimplexResidueHost
