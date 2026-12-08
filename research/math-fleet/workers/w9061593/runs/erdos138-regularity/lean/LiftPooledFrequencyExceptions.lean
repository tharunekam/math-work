import PoolTruePhysicalFrequencyModels

open Finset Classical E138Regularity.Higher

namespace E138Regularity.PhysicalProbeSampling

/-- Lift the exceptional scalar model-occurrences of the horizontal induction
to actual original sites. Since packages lie in the original marked set,
each physical input column is charged at most p times, independently of the
number of charts and their possibly repeated frequencies. -/
theorem lift_pooled_frequency_exceptions {I : Type*} {n p : ℕ} [Fact p.Prime]
    (A : Finset ((Fin (n+1) → ZMod p) × ZMod p))
    (F : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod p)) (axes : List (Equiv.Perm (Fin (n+1))))
    (oriented : ∀ i : Fin (n+1), Equiv.swap 0 i ∈ axes) (v : ℕ) (r : ℝ)
    (packages : List (TruePhysicalChartPackage n p I))
    (trueModels : ∀ c ∈ packages, c.sites ⊆ A ∧ c.genuine A F axes v r) :
    let P := pooledPhysicalFrequencyModels packages
    ∀ (bad : Finset (Fin P.length × (Fin (n+1) → ZMod p)))
      (values : (Fin (n+1) → ZMod p) → Finset (ZMod p)),
      (∀ i x, x ∈ (P.get i).1 → (i,x) ∉ bad → (P.get i).2 x ∈ values x) →
      ∃ lost ⊆ A, lost.card ≤ bad.card*p ∧
        ∀ c ∈ packages, ∀ x z, (x,z) ∈ c.sites → (x,z) ∉ lost →
          ∀ χ ∈ c.generators (x-c.origin), AddChar.zmodAddEquiv.symm χ ∈ values x := by
  classical
  intro P bad values modeled
  let cols := bad.image Prod.snd
  let lost := A.filter (fun t => t.1 ∈ cols)
  have sub : lost ⊆ cols ×ˢ (univ : Finset (ZMod p)) := by
    intro t ht
    exact mem_product.mpr ⟨(mem_filter.mp ht).2,mem_univ _⟩
  have size : lost.card ≤ bad.card*p := by
    calc
      _ ≤ (cols ×ˢ (univ : Finset (ZMod p))).card := card_le_card sub
      _ = cols.card*p := by simp [ZMod.card]
      _ ≤ _ := Nat.mul_le_mul_right _ card_image_le
  obtain ⟨_,_,cover⟩ := pool_true_physical_frequency_models A F axes oriented v r packages (fun c hc => (trueModels c hc).2)
  refine ⟨lost,filter_subset _ _,size,?_⟩
  intro c hc x z site kept χ hχ
  have col : x ∉ cols := fun mem => kept (mem_filter.mpr ⟨(trueModels c hc).1 site,mem⟩)
  obtain ⟨s,hs,hx,eq⟩ := cover c hc x z site χ hχ
  obtain ⟨i,ei⟩ := List.mem_iff_get.mp hs
  have exc : (i,x) ∉ bad := fun k => col (mem_image_of_mem Prod.snd k)
  rw [←eq,←ei]
  exact modeled i x (ei.symm ▸ hx) exc

end E138Regularity.PhysicalProbeSampling
