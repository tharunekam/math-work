import RamseyOptimalLayers
import RamseyOddBudget
import RegisteredRamseyFour

namespace Erdos77HalfTrace

open Finset SimpleGraph

/-- Every odd index at least 31 has a finite complementary trace system
at the actual diagonal Ramsey threshold, obeying every Pascal face bound.
This asserts a trace family and imposes no edges on its members. -/
theorem all_odd_from_thirty_one (t : ℕ) (ht : 15≤t) :
    ∃ (w : ℕ) (B : Finset (Finset (Fin (2*t)) × Finset (Fin w))),
      B.card=2*(diagonalRamsey (2*t+1)-1) ∧
      (∀ p∈B,p.1.card=t ∧ p.2.card=1) ∧
      (∀ z,(B.filter (fun p => z∈p.1)).card=diagonalRamsey (2*t+1)-1) ∧
      (∀ T : Finset (Fin (2*t)),
        1+(B.filter (fun p => p.1⊆T)).card≤((2*t+1)+T.card).choose T.card) := by
  classical
  let a := (2*t-1).choose t
  let b := ((2*t+1)+(2*t-1)).choose (2*t-1)
  let w := (b-1)/a
  let I := (Finset.univ : Finset (Fin (2*t)))
  let labels := (Finset.univ : Finset (Fin w)).powersetCard 1
  let pin : Fin (2*t) := ⟨0,by omega⟩
  have lab : labels.card=w := by simp [labels]
  have identity : (2*t-1).choose (t-1)=a := by
    apply Nat.choose_symm_of_eq_add
    omega
  have seed : classicalRamsey 4 4=18 := OMA.solution
  have opt := optimal_integer_labels t (by omega)
  have room := Erdos77PascalDeficit.odd_budget seed t ht
  have enough : diagonalRamsey (2*t+1)-1≤(I.card-1).choose (t-1)*labels.card := by
    rw [lab,show I.card=2*t by simp [I],identity]
    exact room.trans opt.1
  obtain ⟨B,count,data,coord,face⟩ := exists_labeled_profile I labels pin t
    (diagonalRamsey (2*t+1)-1) (by omega) (Finset.mem_univ _) (by simp [I]) enough
  refine ⟨w,B,count,?_,fun z => coord z (Finset.mem_univ _),?_⟩
  · intro p hp
    have h := data p hp
    exact ⟨h.2.1,(Finset.mem_powersetCard.mp h.2.2).2⟩
  · intro T
    have bound := face T
    rw [lab,Nat.mul_comm] at bound
    have size : T.card≤2*t := by simpa only [Fintype.card_fin] using Finset.card_le_univ T
    have cap := opt.2 T.card size
    omega

end Erdos77HalfTrace

#print axioms OMA.solution
#print axioms Erdos77HalfTrace.all_odd_from_thirty_one
