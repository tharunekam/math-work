import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

namespace Erdos132.CappedOddAverages
open Finset

def Uniform (k : Nat) (r : Fin k → Nat) : Prop := ∀ c, r c=2*k-1
def EvenPolygon (k : Nat) (r : Fin k → Nat) : Prop :=
  ∃ d : Fin k, ∀ c, r c=if c=d then k else 2*k

private theorem coprime_factor {k : Nat} (hk : 1≤k) : Nat.gcd k (2*k-1)=1 := by
  change Nat.Coprime k (2*k-1)
  rw [show 2*k-1=k+(k-1) by omega,Nat.coprime_self_add_right]
  exact (Nat.coprime_self_sub_right (m:=1) (n:=k) hk).mpr (by simp)

/-- Across an odd-order deletion deck, the two even-order polygon histograms
force all global frequencies to equal the odd order, for every k≥5. -/
theorem all_frequencies {k : Nat} (hk : 5≤k) (freq : Fin k → Nat)
    (card : Fin (2*k+1) → Fin k → Nat)
    (profiles : ∀ i, Uniform k (card i) ∨ EvenPolygon k (card i))
    (cap : ∀ c,freq c≤2*k+3) (survives : ∀ i c,card i c≤freq c)
    (total : ∑ c,freq c=k*(2*k+1)) (mean : ∀ c,∑ i,card i c=(2*k-1)*freq c) :
    ∀ c,freq c=2*k+1 := by
  have pos : 0<k := by omega
  letI : NeZero k := ⟨pos.ne'⟩
  have unit := coprime_factor (show 1≤k by omega)
  have someU : ∃ i, Uniform k (card i) := by
    by_contra none
    have bound (c : Fin k) : freq c≤2*k := by
      have zero (i : Fin (2*k+1)) : card i c ≡ 0 [MOD k] := by
        rcases profiles i with u|⟨d,eq⟩
        · exact False.elim (none ⟨i,u⟩)
        · by_cases he : c=d <;> simp [eq,he,Nat.ModEq]
      have sum : (∑ i,card i c) ≡ 0 [MOD k] := Nat.ModEq.sum_zero (fun i _ => zero i)
      rw [mean] at sum
      have canceled : freq c ≡ 0 [MOD k] := Nat.ModEq.cancel_left_of_coprime unit (by simpa using sum)
      obtain ⟨j,hj⟩ := Nat.modEq_zero_iff_dvd.mp canceled
      by_cases low : j≤2
      · have lu := Nat.mul_le_mul_left k low
        omega
      · have lu := Nat.mul_le_mul_left k (show 3≤j by omega)
        have hi := cap c
        omega
    have upper : (∑ c,freq c)≤∑ _c : Fin k,2*k := sum_le_sum (fun c _=>bound c)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
    rw [total] at upper
    exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left (show 2*k<2*k+1 by omega) pos)) upper
  obtain ⟨site,unif⟩ := someU
  have low (c : Fin k) : 2*k-1≤freq c := (unif c) ▸ survives site c
  have equal (c e : Fin k) : freq c=freq e := by
    have sum : (∑ i,card i c) ≡ (∑ i,card i e) [MOD k] := by
      apply Nat.ModEq.sum
      intro i _
      rcases profiles i with u|⟨d,eq⟩
      · rw [u c,u e]
      · by_cases hc : c=d <;> by_cases he : e=d <;> simp [eq,hc,he,Nat.ModEq]
    rw [mean c,mean e] at sum
    have same : freq c ≡ freq e [MOD k] := Nat.ModEq.cancel_left_of_coprime unit sum
    apply same.eq_of_abs_lt
    rw [abs_lt]
    have uc := cap c
    have ue := cap e
    have lc := low c
    have le := low e
    omega
  have duplicate : (∑ c,freq c)=∑ _c : Fin k,freq 0 :=
    sum_congr rfl (fun c _=>equal c 0)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at duplicate
  have center : freq 0=2*k+1 := Nat.eq_of_mul_eq_mul_left pos (duplicate.symm.trans total)
  exact fun c => (equal c 0).trans center

/-- If an even regular polygon below a distinguished deletion has per-hue
degree at most two, the other cards preserve at least 2k−2 entries per hue.
The diameter-profile card is then incompatible with the deletion sum. -/
theorem all_uniform {k : Nat} (hk : 5≤k) (freq : Fin k → Nat)
    (card : Fin (2*k+1) → Fin k → Nat)
    (profiles : ∀ i, Uniform k (card i) ∨ EvenPolygon k (card i))
    (cap : ∀ c,freq c≤2*k+3) (survives : ∀ i c,card i c≤freq c)
    (total : ∑ c,freq c=k*(2*k+1)) (mean : ∀ c,∑ i,card i c=(2*k-1)*freq c)
    (otherLower : ∀ i,EvenPolygon k (card i) → ∀ j,j≠i → ∀ c,2*k-2≤card j c) :
    ∀ i, Uniform k (card i) := by
  have uniformFreq := all_frequencies hk freq card profiles cap survives total mean
  intro i
  rcases profiles i with uniform|even
  · exact uniform
  · exfalso
    obtain ⟨c,short⟩ := even
    have small : card i c=k := by simpa using short c
    have others (j : Fin (2*k+1)) (ne : j≠i) : Uniform k (card j) := by
      rcases profiles j with u|⟨e,bad⟩
      · exact u
      · have lo := otherLower i ⟨c,short⟩ j ne e
        have sh : card j e=k := by simpa using bad e
        omega
    have subtotal : ∑ j∈univ.erase i,card j c=(2*k)*(2*k-1) := by
      calc ∑ j∈univ.erase i,card j c=∑ _j∈(univ : Finset (Fin (2*k+1))).erase i,2*k-1 :=
             sum_congr rfl (fun j hj=>others j (mem_erase.mp hj).1 c)
           _=(2*k)*(2*k-1) := by simp
    have partition := sum_erase_add (s:=(univ : Finset (Fin (2*k+1))))
      (f:=fun j=>card j c) (mem_univ i)
    rw [subtotal,small,mean c,uniformFreq c] at partition
    have pred : 2*k-1+1=2*k := by omega
    nlinarith

end Erdos132.CappedOddAverages
#print axioms Erdos132.CappedOddAverages.all_frequencies
#print axioms Erdos132.CappedOddAverages.all_uniform
