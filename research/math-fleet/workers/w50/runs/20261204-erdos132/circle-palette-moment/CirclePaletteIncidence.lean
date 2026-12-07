import Mathlib

namespace Erdos132.CirclePaletteMoment
open Finset
open scoped BigOperators

/-- The finite sum of squares inequality over naturals, in the form used
for palette incidence counts. -/
private theorem squares {α : Type*} (V : Finset α) (f : α → ℕ) :
    (∑x∈V,f x)^2 ≤ V.card*(∑x∈V,(f x)^2) := by
  classical
  have point (i j : α) : 2*(f i*f j)≤(f i)^2+(f j)^2 := by
    have h : (2:ℤ)*((f i:ℤ)*(f j:ℤ))≤(f i:ℤ)^2+(f j:ℤ)^2 := by
      nlinarith only [sq_nonneg ((f i:ℤ)-(f j:ℤ))]
    exact_mod_cast h
  have h := sum_le_sum (s:=V) (fun i _ => sum_le_sum (s:=V) (fun j _ => point i j))
  have left : (∑i∈V,∑j∈V,2*(f i*f j))=2*(∑i∈V,f i)^2 := by
    simp only [←mul_sum,←sum_mul,pow_two]
  have right : (∑i∈V,∑j∈V,((f i)^2+(f j)^2))=2*(V.card*(∑i∈V,(f i)^2)) := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    ring
  rw [left,right] at h
  omega

/-- Exact second-moment budget for a family whose distinct members have
at most I common labels. Both the observers and the labels are finite. -/
theorem palette_moment {α β : Type*} [DecidableEq β] (P : Finset α) (V : Finset β)
    (row : α → Finset β) (bounded : ∀p∈P,row p⊆V) (I : ℕ)
    (shared : ∀p∈P,∀q∈P,p≠q → (row p ∩ row q).card≤I) :
    (∑p∈P,(row p).card)^2 ≤ V.card*((∑p∈P,(row p).card)+P.card*(P.card-1)*I) := by
  classical
  let hit (p : α) (d : β) : ℕ := if d∈row p then 1 else 0
  have trim (W : Finset β) (hW : W⊆V) : V.filter (fun d => d∈W)=W := by
    ext d
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hW h,h⟩⟩
  have one (p : α) (hp : p∈P) : (∑d∈V,hit p d)=(row p).card := calc
    _=∑_d∈V.filter (fun d => d∈row p),(1:ℕ) := by rw [sum_filter]
    _=_ := by rw [trim _ (bounded p hp)]; simp
  have two (p q : α) (hp : p∈P) :
      (∑d∈V,hit p d*hit q d)=(row p ∩ row q).card := calc
    _=∑_d∈V.filter (fun d => d∈row p ∩ row q),(1:ℕ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases h : d∈row p <;> by_cases k : d∈row q <;> simp [hit,h,k]
    _=_ := by rw [trim _ (fun d hd => bounded p hp (mem_inter.mp hd).1)]; simp
  let c (d : β) := ∑p∈P,hit p d
  have first : (∑d∈V,c d)=∑p∈P,(row p).card := calc
    _=∑p∈P,∑d∈V,hit p d := sum_comm
    _=_ := sum_congr rfl one
  have second : (∑d∈V,(c d)^2)=∑p∈P,∑q∈P,(row p ∩ row q).card := calc
    _=∑d∈V,∑p∈P,∑q∈P,hit p d*hit q d := by simp only [c,pow_two,sum_mul,mul_sum]
    _=∑p∈P,∑d∈V,∑q∈P,hit p d*hit q d := sum_comm
    _=∑p∈P,∑q∈P,∑d∈V,hit p d*hit q d := sum_congr rfl (fun _ _ => sum_comm)
    _=_ := sum_congr rfl (fun p hp => sum_congr rfl (fun q _ => two p q hp))
  have one_sum (p : α) (hp : p∈P) :
      (∑q∈P,(row p ∩ row q).card)≤(row p).card+(P.card-1)*I := by
    have h : (∑q∈P.erase p,(row p ∩ row q).card)≤∑_q∈P.erase p,I := sum_le_sum
      (fun q hq => shared p hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm)
    have eq := sum_erase_add P (fun q => (row p ∩ row q).card) hp
    simp only [sum_const,nsmul_eq_mul,card_erase_of_mem hp] at h
    simp only [inter_self] at eq
    omega
  have all := sum_le_sum (s:=P) one_sum
  have value : (∑p∈P,((row p).card+(P.card-1)*I)) =
      (∑p∈P,(row p).card)+P.card*(P.card-1)*I := by
    simp [sum_add_distrib,mul_assoc]
  rw [value] at all
  have sq := squares V c
  rw [first,second] at sq
  exact sq.trans (Nat.mul_le_mul_left _ all)

end Erdos132.CirclePaletteMoment
#print axioms Erdos132.CirclePaletteMoment.palette_moment
