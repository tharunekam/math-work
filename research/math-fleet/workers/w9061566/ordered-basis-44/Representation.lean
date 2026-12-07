import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3
import Mathlib

/-! Certified lower-half example for the finite ordered-representation problem. -/
open Finset AdditiveCombinatorics
namespace E28Examples

def hits (xs : List ℕ) (n : ℕ) : ℕ :=
  (xs.filter fun a => decide (a ≤ n) && xs.contains (n-a)).length

theorem representation_eq_hits (xs : List ℕ) (distinct : xs.Nodup) (n : ℕ) :
    sumRep (xs.toFinset : Set ℕ) n = hits xs n := by
  classical
  let ok (a : ℕ) : Bool := decide (a ≤ n) && xs.contains (n-a)
  let S := xs.toFinset
  let A := (xs.filter ok).toFinset
  have memA (a : ℕ) : a ∈ A ↔ a ∈ S ∧ a ≤ n ∧ n-a ∈ S := by
    simp [A,S,ok]
  have pairs : ((S ×ˢ S).filter (fun p : ℕ × ℕ => p.1+p.2=n)) =
      A.image (fun a => (a,n-a)) := by
    ext p
    obtain ⟨a,b⟩ := p
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha,hb⟩,sum⟩
      have y : n-a=b := by omega
      exact ⟨a,(memA a).mpr ⟨ha,by omega,by rwa [y]⟩,rfl,y⟩
    · rintro ⟨a',ha',rfl,hb⟩
      obtain ⟨ha,le,hm⟩ := (memA a').mp ha'
      exact ⟨⟨ha,by rwa [←hb]⟩,by omega⟩
  have first : sumRep (S : Set ℕ) n =
      ((S ×ˢ S).filter (fun p : ℕ × ℕ => p.1+p.2=n)).card := by
    rw [sumRep_def]
    congr 1
    ext ⟨a,b⟩
    simp only [Finset.mem_filter,Finset.mem_product,
      Finset.HasAntidiagonal.mem_antidiagonal,Finset.mem_coe]
    exact and_comm
  rw [first,pairs,Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq)]
  exact List.toFinset_card_of_nodup (distinct.filter _)

def lower : List ℕ := [0,1,2,3,5,7,9,11,12,17,20,30,32,36,39,49,54,64,70,77,81,90,96,97,107,114,128,137,152,163,176,180,183,211,219,237,238,252,260,278,286,300,314,318]

theorem distinct : lower.Nodup := by decide +kernel
theorem card_lower : lower.toFinset.card = 44 := List.toFinset_card_of_nodup distinct
theorem upper_elements : lower.all (· ≤ 318) = true := by decide +kernel


end E28Examples
