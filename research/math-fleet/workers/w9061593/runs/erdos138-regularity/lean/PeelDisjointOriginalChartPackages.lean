import Mathlib

open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- Each extraction is run on the actual remainder. The selected physical
packages are pairwise disjoint, as is the exceptional remainder; the sum of
their unmodified site counts is exactly the input count. -/
theorem peel_disjoint_original_chart_packages {X C : Type*} (A : Finset X)
    (sites : C → Finset X) (certified : C → Prop) {T u : ℕ} (step : 0<u)
    (extract : ∀ R ⊆ A, T ≤ R.card → ∃ c, u ≤ (sites c).card ∧ sites c ⊆ R ∧ certified c) :
    ∃ (L : List C) (R : Finset X), R ⊆ A ∧ R.card<T ∧ L.length*u ≤ A.card ∧
      (L.map (fun c => (sites c).card)).sum+R.card=A.card ∧
      L.Pairwise (fun c d => Disjoint (sites c) (sites d)) ∧
      (∀ c ∈ L, sites c ⊆ A ∧ certified c ∧ Disjoint (sites c) R) ∧
      ∀ x ∈ A, x ∈ R ∨ ∃ c ∈ L, x ∈ sites c := by
  classical
  have loop (k : ℕ) : ∀ A' : Finset X, A' ⊆ A → A'.card=k →
      ∃ (L : List C) (R : Finset X), R ⊆ A' ∧ R.card<T ∧ L.length*u ≤ A'.card ∧
        (L.map (fun c => (sites c).card)).sum+R.card=A'.card ∧
        L.Pairwise (fun c d => Disjoint (sites c) (sites d)) ∧
        (∀ c ∈ L, sites c ⊆ A' ∧ certified c ∧ Disjoint (sites c) R) ∧
        ∀ x ∈ A', x ∈ R ∨ ∃ c ∈ L, x ∈ sites c := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A' sub size
      by_cases small : A'.card<T
      · exact ⟨[],A',Subset.rfl,small,by simp,by simp,by simp,by simp,fun x hx => Or.inl hx⟩
      obtain ⟨c,many,inside,law⟩ := extract A' sub (le_of_not_gt small)
      let B := A' \ sites c
      have split : B.card+(sites c).card=A'.card := card_sdiff_add_card_eq_card inside
      have dec : B.card<k := by omega
      obtain ⟨L,R,rem,cheap,cost,total,pairs,ok,all⟩ := ih B.card dec B (sdiff_subset.trans sub) rfl
      have sep (E : Finset X) (e : E ⊆ B) : Disjoint (sites c) E :=
        disjoint_left.mpr (fun _ hx he => (mem_sdiff.mp (e he)).2 hx)
      refine ⟨c::L,R,rem.trans sdiff_subset,cheap,?_,?_,?_,?_,?_⟩
      · rw [List.length_cons,Nat.succ_mul]
        omega
      · simp only [List.map_cons,List.sum_cons]
        omega
      · exact List.pairwise_cons.mpr ⟨fun d hd => sep _ (ok d hd).1,pairs⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl|hd
        · exact ⟨inside,law,sep _ rem⟩
        · exact ⟨(ok d hd).1.trans sdiff_subset,(ok d hd).2⟩
      · intro x hx
        by_cases present : x ∈ sites c
        · exact Or.inr ⟨c,List.mem_cons_self,present⟩
        · rcases all x (mem_sdiff.mpr ⟨hx,present⟩) with hr|⟨d,hd,hit⟩
          · exact Or.inl hr
          · exact Or.inr ⟨d,List.mem_cons_of_mem _ hd,hit⟩
  exact loop A.card A Subset.rfl rfl

end E138Regularity.PhysicalProbeSampling
