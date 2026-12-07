prelude
import RamseyWitnessProduct
import RamseyPaleyFourCores

namespace Erdos77PaleyFourCapacity

open Erdos77PaleyBase Erdos77PaleyTensor Erdos77WitnessProduct

def outsiders (M : List Nat) := (List.range 17).filter (fun v => !(M.contains v))

def old (M : List Nat) (i : Nat) :=
  let e := (edgePairs M)[i]?.getD (0,0)
  (outsiders M).filter (fun v => red v e.1 == red e.1 e.2 && red v e.2 == red e.1 e.2)

def indicator (xs : List Nat) (v : Nat) : Nat := if xs.contains v then 1 else 0

private theorem exact_of_certificate (M E X : List Nat) (s K : Nat)
    (valid : ∀ i, i∈E → i∈List.range 6)
    (cover : ∀ f, total (outsiders M) f ≤ total E (fun i => total (old M i) f))
    (count : total (outsiders M) (indicator X) = E.length)
    (clean : (List.range 6).all (fun i => decide (total (old M i) (indicator X) ≤ 1)) = true) :
    (∀ f, Capped (List.range 6) (old M) s K f → wordSum (outsiders M) s f ≤ E.length^s*K) ∧
    ∃ f, Capped (List.range 6) (old M) s K f ∧ wordSum (outsiders M) s f = E.length^s*K := by
  refine ⟨cover_upper _ _ _ _ valid cover s K, fun t => K*weight (indicator X) t, ?_, ?_⟩
  · exact cap_scaled_product _ _ _ (fun i hi => of_decide_eq_true (List.all_eq_true.mp clean i hi)) s K
  · rw [word_scale,product_mass,count,Nat.mul_comm]

private theorem cover_first (f : Nat → Nat) :
    total (outsiders [0,1,3,4]) f ≤ total [0,1,2,4,5] (fun i => total (old [0,1,3,4] i) f) := by
  change (f 2 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + 0))))))))))))) ≤ ((f 2 + (f 9 + (f 16 + 0))) + ((f 6 + (f 10 + (f 14 + 0))) + ((f 2 + (f 8 + (f 13 + 0))) + ((f 7 + (f 11 + (f 15 + 0))) + ((f 2 + (f 5 + (f 12 + 0))) + 0)))))
  omega

theorem first_maximum (s K : Nat) :
    (∀ f, Capped (List.range 6) (old [0,1,3,4]) s K f → wordSum (outsiders [0,1,3,4]) s f ≤ 5^s*K) ∧
    ∃ f, Capped (List.range 6) (old [0,1,3,4]) s K f ∧ wordSum (outsiders [0,1,3,4]) s f = 5^s*K := by
  apply exact_of_certificate [0,1,3,4] [0,1,2,4,5] [9,6,8,7,12] s K
  · intro i hi
    exact List.contains_iff_mem.mp (List.all_eq_true.mp
      (show ([0,1,2,4,5] : List Nat).all (List.range 6).contains = true by decide +kernel) i hi)
  · exact cover_first
  · decide +kernel
  · decide +kernel

private theorem cover_second (f : Nat → Nat) :
    total (outsiders [0,1,4,5]) f ≤ total [0,1,2,3,4,5] (fun i => total (old [0,1,4,5] i) f) := by
  change (f 2 + (f 3 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + 0))))))))))))) ≤ ((f 2 + (f 9 + (f 16 + 0))) + ((f 2 + (f 8 + (f 13 + 0))) + ((f 10 + (f 11 + (f 12 + 0))) + ((f 7 + (f 11 + (f 15 + 0))) + ((f 3 + (f 9 + (f 14 + 0))) + ((f 3 + (f 6 + (f 13 + 0))) + 0))))))
  omega

theorem second_maximum (s K : Nat) :
    (∀ f, Capped (List.range 6) (old [0,1,4,5]) s K f → wordSum (outsiders [0,1,4,5]) s f ≤ 6^s*K) ∧
    ∃ f, Capped (List.range 6) (old [0,1,4,5]) s K f ∧ wordSum (outsiders [0,1,4,5]) s f = 6^s*K := by
  apply exact_of_certificate [0,1,4,5] [0,1,2,3,4,5] [16,8,10,7,14,6] s K
  · intro i hi
    exact List.contains_iff_mem.mp (List.all_eq_true.mp
      (show ([0,1,2,3,4,5] : List Nat).all (List.range 6).contains = true by decide +kernel) i hi)
  · exact cover_second
  · decide +kernel
  · decide +kernel

private theorem unit_code (M X : List Nat) (q s : Nat)
    (count : total (outsiders M) (indicator X) = q)
    (clean : (List.range 6).all (fun i => decide (total (old M i) (indicator X) ≤ 1)) = true) :
    ∃ f, (∀ t, f t=0 ∨ f t=1) ∧ Capped (List.range 6) (old M) s 1 f ∧
      wordSum (outsiders M) s f=q^s := by
  refine ⟨weight (indicator X), weight_indicator _ ?_, ?_, ?_⟩
  · intro x; unfold indicator; split <;> simp
  · simpa only [Nat.one_mul] using cap_scaled_product _ _ _
      (fun i hi => of_decide_eq_true (List.all_eq_true.mp clean i hi)) s 1
  · rw [product_mass,count]

theorem first_binary_code (s : Nat) :
    ∃ f, (∀ t, f t=0 ∨ f t=1) ∧ Capped (List.range 6) (old [0,1,3,4]) s 1 f ∧
      wordSum (outsiders [0,1,3,4]) s f = 5^s := by
  apply unit_code _ [9,6,8,7,12] <;> decide +kernel

theorem second_binary_code (s : Nat) :
    ∃ f, (∀ t, f t=0 ∨ f t=1) ∧ Capped (List.range 6) (old [0,1,4,5]) s 1 f ∧
      wordSum (outsiders [0,1,4,5]) s f = 6^s := by
  apply unit_code _ [16,8,10,7,14,6] <;> decide +kernel

end Erdos77PaleyFourCapacity
#print axioms Erdos77PaleyFourCapacity.first_maximum
#print axioms Erdos77PaleyFourCapacity.second_maximum
#print axioms Erdos77PaleyFourCapacity.first_binary_code
#print axioms Erdos77PaleyFourCapacity.second_binary_code
