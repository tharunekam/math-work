import FleetHelpers.FourLocalOrientation

noncomputable section
namespace FleetHelpers.LocalDefects
open Finset FleetHelpers.SubsetSampling FleetHelpers.OrientationClasses
variable {V : Type*} [Fintype V] [DecidableEq V]

def badThree (r : V→V→Prop) : Finset (Finset V) := by
  classical
  exact (univ.powersetCard 3).filter fun e=>∃ i j k : V,e={i,j,k} ∧
    blank r i j ∧ blank r j k ∧ ¬blank r i k

def badCycle (r : V→V→Prop) : Finset (Finset V) := by
  classical
  exact (univ.powersetCard 4).filter fun e=>∃ i j k l : V,e={i,j,k,l} ∧
    blank r i k ∧ blank r j l ∧ r i j ∧ r j k ∧ r k l ∧ r l i

theorem witnesses (r : V→V→Prop) (a : ∀ {i j},r i j→¬r j i) (S : Finset V)
    (bad : S∈FourLocalOrientation.badFour r) :
    S∈badCycle r ∨ 0<(inside (badThree r) S).card := by
  classical
  have card := (mem_powersetCard.mp (mem_filter.mp bad).1).2
  have no := (mem_filter.mp bad).2
  change ¬FourLocalOrientation.good r S at no
  by_cases trans : ∀ i∈S,∀ j∈S,∀ k∈S,blank r i j→blank r j k→blank r i k
  · left
    have fail : ¬(∀ i∈S,∀ j∈S,∀ k∈S,∀ l∈S,blank r i k→blank r j l→r i j→r j k→r k l→r l i→False) :=
      fun h=>no ⟨trans,h⟩
    push Not at fail
    obtain ⟨i,hi,j,hj,k,hk,l,hl,b₁,b₂,ij,jk,kl,li⟩ := fail
    have irr (v : V) : ¬r v v := fun h=>a h h
    have size : ({i,j,k,l}:Finset V).card=4 := Finset.card_eq_four.mpr
      ⟨i,j,k,l,fun h=>irr _ (h ▸ ij),fun h=>a ij (h.symm ▸ jk),fun h=>irr _ (h ▸ li),
        fun h=>irr _ (h ▸ jk),fun h=>a jk (h.symm ▸ kl),fun h=>irr _ (h ▸ kl),rfl⟩
    have sub : ({i,j,k,l}:Finset V)⊆S := insert_subset hi (insert_subset hj (insert_subset hk (singleton_subset_iff.mpr hl)))
    have eq := eq_of_subset_of_card_le sub (by omega)
    exact mem_filter.mpr ⟨(mem_filter.mp bad).1,⟨i,j,k,l,eq.symm,b₁,b₂,ij,jk,kl,li⟩⟩
  · right
    push Not at trans
    obtain ⟨i,hi,j,hj,k,hk,u,v,w⟩ := trans
    have refl (v : V) : blank r v v := ⟨fun h=>a h h,fun h=>a h h⟩
    have ij : i≠j := by rintro rfl; exact w v
    have ik : i≠k := by rintro rfl; exact w (refl _)
    have jk : j≠k := by rintro rfl; exact w u
    have T : ({i,j,k}:Finset V)∈badThree r := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _,Finset.card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩⟩,
       ⟨i,j,k,rfl,u,v,w⟩⟩
    exact card_pos.mpr ⟨{i,j,k},mem_filter.mpr ⟨T,insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))⟩⟩

theorem bound (r : V→V→Prop) (a : ∀ {i j},r i j→¬r j i) :
    (FourLocalOrientation.badFour r).card≤(badCycle r).card+(badThree r).card*(Fintype.card V-3) := by
  classical
  let U := (univ : Finset V).powersetCard 4
  have local (S : Finset V) (_ : S∈U) : (if S∈FourLocalOrientation.badFour r then 1 else 0)≤
      (if S∈badCycle r then 1 else 0)+(inside (badThree r) S).card := by
    by_cases bad : S∈FourLocalOrientation.badFour r
    · obtain cycle|triple := witnesses r a S bad
      · simp [bad,cycle]
      · by_cases cycle : S∈badCycle r <;> simp [bad,cycle] <;> omega
    · simp [bad]
  have total := sum_le_sum local
  rw [sum_add_distrib] at total
  have count (F : Finset (Finset V)) (sub : F⊆U) :
      (∑ S∈U,if S∈F then 1 else 0)=F.card := by
    rw [← sum_filter]
    have eq : U.filter (·∈F)=F := by
      ext S
      exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨sub h,h⟩⟩
    simp [eq]
  rw [count _ (fun _ h=>(mem_filter.mp h).1),count _ (fun _ h=>(mem_filter.mp h).1)] at total
  have inc := incidence (badThree r) 3 4 (by decide)
    (fun e h=>(mem_powersetCard.mp (mem_filter.mp h).1).2)
  change (∑ S∈U,_) = _ at inc
  rw [inc] at total
  simpa using total

#print axioms witnesses
#print axioms bound
end FleetHelpers.LocalDefects
