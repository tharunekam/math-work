import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card

namespace FleetHelpers.OrderedTripleCount
open Finset
variable {V : Type*} [DecidableEq V]

abbrev Tagged (V : Type*) := Σ _ : Finset V, Σ _ : V, Σ _ : V,V

def records (H : Finset (Finset V)) : Finset (Tagged V) :=
  H.sigma fun e=>e.sigma fun i=>(e.erase i).sigma fun j=>(e.erase i).erase j

def triple (t : Tagged V) : V × V × V := (t.2.1,t.2.2.1,t.2.2.2)

theorem card_records (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3) :
    (records H).card=6*H.card := by
  unfold records
  simp only [card_sigma]
  calc
    _ = ∑ e∈H,(6:ℕ) := by
      apply sum_congr rfl
      intro e he
      calc
        _ = ∑ i∈e,(2:ℕ) := by
          apply sum_congr rfl
          intro i hi
          calc
            _ = ∑ j∈e.erase i,(1:ℕ) := by
              apply sum_congr rfl
              intro j hj
              rw [card_erase_of_mem hj,card_erase_of_mem hi,hu e he]
            _ = 2 := by simp [card_erase_of_mem hi,hu e he]
        _ = 6 := by simp [hu e he]
    _ = _ := by simp [Nat.mul_comm]

theorem recover (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3)
    (t : Tagged V) (ht : t∈records H) : {t.2.1,t.2.2.1,t.2.2.2}=t.1 := by
  rcases t with ⟨e,i,j,k⟩
  simp only [records,mem_sigma,mem_erase] at ht
  obtain ⟨h,hi,⟨ji,hj⟩,kj,ki,hk⟩ := ht
  change ({i,j,k} : Finset V)=e
  apply eq_of_subset_of_card_le
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact hi
    · exact hj
    · exact hk
  · simp [hu e h,Ne.symm ji,Ne.symm ki,Ne.symm kj]

theorem injective_on (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3) :
    Set.InjOn triple (records H : Set (Tagged V)) := by
  rintro ⟨e,i,j,k⟩ he ⟨f,a,b,c⟩ hf same
  change (i,j,k)=(a,b,c) at same
  cases same
  have first := recover H hu ⟨e,i,j,k⟩ he
  have second := recover H hu ⟨f,i,j,k⟩ hf
  have ef : e=f := first.symm.trans second
  subst f
  rfl

/-- An arbitrary family of triples below a predicate accounts for exactly
six distinct ordered words per hyperedge, even if other words permit repeats. -/
theorem bound [Fintype V] (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3)
    (P : V → V → V → Prop) [DecidablePred (fun a : V×V×V=>P a.1 a.2.1 a.2.2)]
    (sub : ∀ i j k,({i,j,k}:Finset V)∈H → P i j k) :
    6*H.card≤(univ.filter (fun a : V×V×V=>P a.1 a.2.1 a.2.2)).card := by
  have incl : (records H).image triple⊆univ.filter (fun a : V×V×V=>P a.1 a.2.1 a.2.2) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    apply mem_filter.mpr
    refine ⟨mem_univ _,sub _ _ _ ?_⟩
    change {t.2.1,t.2.2.1,t.2.2.2}∈H
    rw [recover H hu t ht]
    exact (mem_sigma.mp ht).1
  have le := card_le_card incl
  rw [card_image_of_injOn (injective_on H hu),card_records H hu] at le
  exact le

#print axioms card_records
#print axioms recover
#print axioms bound
end FleetHelpers.OrderedTripleCount
