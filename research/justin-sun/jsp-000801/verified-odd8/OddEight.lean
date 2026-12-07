module

public import Odd8Five
public import Odd8Tree
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-! Every set of eight distinct positive odd integers contains a five-element
subset whose 32 subset sums are distinct. -/
@[expose] public section
namespace JSP801.OddEight
open Finset

theorem eight_positive_odds {A : Finset ℤ} (card : A.card = 8)
    (positive : ∀ a ∈ A, 0 < a) (odd : ∀ a ∈ A, a%2 = 1) :
    ∃ B ⊆ A, B.card = 5 ∧ AddDissociated (B : Set ℤ) := by
  classical
  let x := A.orderEmbOfFin card
  have member (i) : x i ∈ A := A.orderEmbOfFin_mem card i
  have ord : Ordered x := ⟨positive _ (member 0),
    x.strictMono (by decide),x.strictMono (by decide),x.strictMono (by decide),
    x.strictMono (by decide),x.strictMono (by decide),x.strictMono (by decide),
    x.strictMono (by decide),fun i ↦ odd _ (member i)⟩
  by_contra fail
  apply ordered_not_everyFiveCollides x ord
  intro i j k l m ij jk kl lm
  by_contra free
  let f : Fin 5 → ℤ := ![x i,x j,x k,x l,x m]
  have independent : SignedIndependent f := independent_five (positive _ (member i))
    (x.strictMono ij) (x.strictMono jk) (x.strictMono kl) (x.strictMono lm)
    (odd _ (member i)) (odd _ (member j)) (odd _ (member k)) (odd _ (member l))
    (odd _ (member m)) free
  obtain ⟨hd,hc⟩ := independent.dissociated_image
  apply fail
  refine ⟨univ.image f,?_,?_,hd⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    fin_cases z <;> simp [f] <;> apply member
  · simpa only [Fintype.card_fin] using hc

theorem at_least_eight_positive_odds {A : Finset ℤ} (card : 8 ≤ A.card)
    (positive : ∀ a ∈ A, 0 < a) (odd : ∀ a ∈ A, a%2 = 1) :
    ∃ B ⊆ A, B.card = 5 ∧ AddDissociated (B : Set ℤ) := by
  obtain ⟨C,subC,cC⟩ := Finset.exists_subset_card_eq card
  obtain ⟨B,subB,hc,hd⟩ := eight_positive_odds cC
    (fun a ha ↦ positive a (subC ha)) (fun a ha ↦ odd a (subC ha))
  exact ⟨B,subB.trans subC,hc,hd⟩

#print axioms eight_positive_odds
#print axioms at_least_eight_positive_odds
end JSP801.OddEight
