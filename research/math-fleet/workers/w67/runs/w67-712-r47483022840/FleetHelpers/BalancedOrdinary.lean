import FleetHelpers.ExactOrderedWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

noncomputable section
namespace FleetHelpers.BalancedOrdinary
open Finset FleetHelpers.RepeatedWords

abbrev Population (m : Fin 3→ℕ) := Σ a : Fin 3,Fin (m a)

def arc (a b : Fin 3) : Prop := b=a+1

def use (a b c : Fin 3) : Prop :=
  (a≠b ∧ a≠c ∧ b≠c) ∨ (a=b ∧ arc a c) ∨ (b=c ∧ arc b a) ∨ (c=a ∧ arc c b)

instance (a b c : Fin 3) : Decidable (use a b c) := by unfold use arc; infer_instance
instance (a b : Fin 3) : Decidable (arc a b) := by unfold arc; infer_instance

def family (m : Fin 3→ℕ) : Finset (Finset (Population m)) := by
  classical
  exact (univ.powersetCard 3).filter fun e=>
    ∀ i∈e,∀ j∈e,∀ k∈e, i≠j → i≠k → j≠k → use i.1 j.1 k.1

theorem uniform (m : Fin 3→ℕ) : ∀ e∈family m,e.card=3 :=
  fun _ he=>(mem_powersetCard.mp (mem_filter.mp he).1).2

theorem perm : ∀ a b c : Fin 3, use a b c →
    use a c b ∧ use b a c ∧ use b c a ∧ use c a b ∧ use c b a := by decide

theorem proper (m : Fin 3→ℕ) (i j k : Population m) (d : distinct (i,j,k)) :
    ({i,j,k}:Finset (Population m))∈family m ↔ use i.1 j.1 k.1 := by
  classical
  obtain ⟨ij,ik,jk⟩ := d
  constructor
  · intro h
    exact (mem_filter.mp h).2 i (by simp) j (by simp) k (by simp) ij ik jk
  · intro h
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨subset_univ _,card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩⟩,?_⟩
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := perm _ _ _ h
    intro a ha b hb c hc ab ac bc
    simp only [mem_insert,mem_singleton] at ha hb hc
    grind

theorem table : ∀ a b : Fin 3,
    (¬arc a a) ∧ (use a a b ↔ arc a b) ∧ (use a b a ↔ arc a b) ∧ (use b a a ↔ arc a b) := by decide

theorem exact_words (m : Fin 3→ℕ) :
    6*(family m).card+3*(univ.filter (fun p : Population m×Population m=>arc p.1.1 p.2.1)).card =
      (univ.filter (fun t : Population m×Population m×Population m=>use t.1.1 t.2.1.1 t.2.2.1)).card := by
  classical
  apply ExactOrderedWords.count (family m) (uniform m) (fun i j k=>use i.1 j.1 k.1) (proper m)
  · intro p hp eq
    have a := (mem_filter.mp hp).2
    rw [eq] at a
    exact (table p.2.1 p.2.1).1 a
  · intro p hp
    have h := (mem_filter.mp hp).2
    obtain ⟨_,x,y,z⟩ := table p.1.1 p.2.1
    exact ⟨x.mpr h,y.mpr h,z.mpr h⟩
  · intro i j k h nd
    by_cases u : i=j
    · subst j
      exact ⟨0,(i,k),mem_filter.mpr ⟨mem_univ _,(table _ _).2.1.mp h⟩,rfl⟩
    by_cases v : i=k
    · subst k
      exact ⟨1,(i,j),mem_filter.mpr ⟨mem_univ _,(table _ _).2.2.1.mp h⟩,rfl⟩
    have z : j=k := by by_contra neq; exact nd ⟨u,v,neq⟩
    subst k
    exact ⟨2,(j,i),mem_filter.mpr ⟨mem_univ _,(table _ _).2.2.2.mp h⟩,rfl⟩

theorem card_as_sum {I : Type*} [Fintype I] (p : I→Prop) [DecidablePred p] :
    (univ.filter p).card=∑ i,if p i then 1 else 0 := by
  have h : (univ.filter p).card=(∑ i∈univ.filter p,(1:ℕ)) := by simp
  rw [h,sum_filter]

theorem raw_count (m : Fin 3→ℕ) :
    6*(family m).card+3*(m 0*m 1+m 1*m 2+m 2*m 0)=
      6*m 0*m 1*m 2+3*((m 0)^2*m 1+(m 1)^2*m 2+(m 2)^2*m 0) := by
  have h := exact_words m
  simp only [card_as_sum,Fintype.sum_prod_type,Fintype.sum_sigma,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  simp only [Fin.sum_univ_succ] at h
  norm_num [arc,use] at h
  linarith only [h]

#print axioms exact_words
#print axioms raw_count
end FleetHelpers.BalancedOrdinary
