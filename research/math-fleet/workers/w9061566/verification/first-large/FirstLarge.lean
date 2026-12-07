import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3
import Mathlib

/-! A finite globally capped basis prefix extracted at the first element above half range. -/

open Finset AdditiveCombinatorics

namespace Erdos28.FirstLarge

def Covers (S : Finset ℕ) (N : ℕ) : Prop :=
  ∀ n ≤ N, ∃ a ∈ S, ∃ b ∈ S, a + b = n

private theorem pair_card (S : Finset ℕ) (n : ℕ) :
    sumRep (S : Set ℕ) n =
      ((S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 + p.2 = n)).card := by
  classical
  rw [sumRep_def]
  congr 1
  ext ⟨a,b⟩
  simp only [Finset.mem_filter, Finset.mem_product,
    Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_coe]
  exact and_comm

private theorem sumRep_mono {A S : Finset ℕ} (h : A ⊆ S) (n : ℕ) :
    sumRep (A : Set ℕ) n ≤ sumRep (S : Set ℕ) n := by
  classical
  rw [pair_card, pair_card]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h ha,h hb⟩,he⟩

/-- If a prefix has just one possible element above N, every sum above 2N
uses that element. There are at most two orders for its other summand. -/
theorem tail_le_two (A : Finset ℕ) (N b n : ℕ)
    (one : ∀ x ∈ A, x ≤ N ∨ x = b) (large : 2*N < n) :
    sumRep (A : Set ℕ) n ≤ 2 := by
  classical
  let candidates : Finset (ℕ × ℕ) := {(b,n-b),(n-b,b)}
  have incl : (A ×ˢ A).filter (fun p : ℕ × ℕ => p.1+p.2=n) ⊆ candidates := by
    intro ⟨x,y⟩ hp
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hm
    change x+y=n at he
    have alternatives : x=b ∨ y=b := by
      rcases one x hx with lx | ex
      · rcases one y hy with ly | ey
        · omega
        · exact Or.inr ey
      · exact Or.inl ex
    simp only [candidates,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    rcases alternatives with left | right
    · exact Or.inl ⟨left,by omega⟩
    · exact Or.inr ⟨by omega,right⟩
  rw [pair_card]
  refine (Finset.card_le_card incl).trans ?_
  exact (Finset.card_insert_le (b,n-b) {(n-b,b)}).trans (by simp)

/-- Convert a cap on the first 2N+1 targets into a cap on every natural
number for an extracted covering prefix whose greatest element exceeds N. -/
theorem extract_globally_capped_prefix (S : Finset ℕ) (N M : ℕ)
    (bounded : S ⊆ Finset.Iic (2*N+1)) (covers : Covers S (2*N+1))
    (two : 2 ≤ M) (cap : ∀ n ≤ 2*N+1, sumRep (S : Set ℕ) n ≤ M) :
    ∃ b, N < b ∧ b ≤ 2*N+1 ∧ ∃ A : Finset ℕ,
      A ⊆ S ∧ b ∈ A ∧ (∀ x ∈ A, x ≤ b) ∧ Covers A b ∧
        (∀ n, sumRep (A : Set ℕ) n ≤ M) := by
  classical
  let upper := S.filter (N < ·)
  have inhabited : upper.Nonempty := by
    obtain ⟨x,hx,y,hy,he⟩ := covers (2*N+1) le_rfl
    by_cases h : N < x
    · exact ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩⟩
    · exact ⟨y,Finset.mem_filter.mpr ⟨hy,by omega⟩⟩
  let b := upper.min' inhabited
  have hb : b ∈ upper := Finset.min'_mem upper inhabited
  obtain ⟨hS,hN⟩ := Finset.mem_filter.mp hb
  have hmax : b ≤ 2*N+1 := Finset.mem_Iic.mp (bounded hS)
  let A := S.filter (· ≤ b)
  have sub : A ⊆ S := Finset.filter_subset _ _
  have haMax : ∀ x ∈ A, x ≤ b := fun _ hx => (Finset.mem_filter.mp hx).2
  have one : ∀ x ∈ A, x ≤ N ∨ x=b := by
    intro x hx
    by_cases h : x ≤ N
    · exact Or.inl h
    · have hx' : x ∈ upper := Finset.mem_filter.mpr ⟨sub hx,by omega⟩
      exact Or.inr (le_antisymm (haMax x hx) (Finset.min'_le _ _ hx'))
  refine ⟨b,hN,hmax,A,sub,Finset.mem_filter.mpr ⟨hS,le_rfl⟩,haMax,?_,?_⟩
  · intro n hn
    obtain ⟨x,hx,y,hy,he⟩ := covers n (hn.trans hmax)
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,by omega⟩,
      y,Finset.mem_filter.mpr ⟨hy,by omega⟩,he⟩
  · intro n
    by_cases hn : n ≤ 2*N+1
    · exact (sumRep_mono sub n).trans (cap n hn)
    · exact (tail_le_two A N b n one (by omega)).trans two

/-- A certified degree bound for cap seven would discharge the whole finite
657-target obstruction in the registered reduction, across all cardinalities. -/
theorem finite_obstruction_of_degree_bound
    (degree : ∀ (A : Finset ℕ) (b : ℕ), b ∈ A → (∀ x ∈ A, x ≤ b) →
      Covers A b → (∀ n, sumRep (A : Set ℕ) n ≤ 7) → b ≤ 328) :
    OMA.R_Erdos28_erdos_28_R1_H1_R3.H1 := by
  intro S bound cov
  by_contra! cap
  obtain ⟨b,greater,_,A,_,mem,largest,covered,global⟩ :=
    extract_globally_capped_prefix S 328 7 bound cov (by decide) cap
  exact (Nat.not_le_of_gt greater) (degree A b mem largest covered global)

end Erdos28.FirstLarge

#print axioms Erdos28.FirstLarge.tail_le_two
#print axioms Erdos28.FirstLarge.extract_globally_capped_prefix
#print axioms Erdos28.FirstLarge.finite_obstruction_of_degree_bound
