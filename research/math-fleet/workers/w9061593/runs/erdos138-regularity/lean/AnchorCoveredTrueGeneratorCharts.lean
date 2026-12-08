import AnchoredTrueRowDifferences
import CoverAllTrueOriginalGeneratorAxes
import TrueOriginalDictionaryBudget

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- Remove the exceptional projected directions before choosing the original
origin. All frequencies in every retained row then occur in the same small
list of separately Freiman models, while the visible heights use a common
physical origin and record the original mixed differences. -/
theorem anchor_covered_true_generator_charts {I : Type*} {n p q : ℕ} [Fintype I] [Fact p.Prime] [Fact q.Prime]
    (A : Finset ((Fin (n+1) → ZMod p) × ZMod p)) (F : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod q))
    (u : Fin 4096 → ZMod p) (a : I → ZMod q) (b : ZMod q) (L : ℕ) (hit : (scalarWindow q L).Nonempty)
    (B : Finset (Fin (n+1) → ZMod p)) (Λ : (Fin (n+1) → ZMod p) → Finset (AddChar (ZMod p) ℂ))
    (S : (Fin (n+1) → ZMod p) → Finset (ZMod p × (I → ZMod q)))
    (g : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod q)) (axes : List (Equiv.Perm (Fin (n+1))))
    {η γ β r : ℝ} (ep : 0<η) (gp : 0<γ) (unit : η^4096*γ^2 ≤ 1)
    (visible : ∀ h ∈ B, ∀ χ ∈ Λ h, let μ := originalMarkWeight A F h
      ∃ w : Fin 4096 → (I → ZMod q), (∀ k, η ≤ μ (u k,w k)) ∧
        γ ≤ ‖fourierCoeff (fun z => (originalFilteredPhysicalRow μ (zipProbe u w) a b L z:ℂ)) χ‖)
    (rank : ∀ h ∈ B, ((Λ h).card:ℝ)*r^2 ≤ 1024)
    (mass : ∀ h ∈ B, β ≤ ∑ z ∈ S h, originalMarkWeight A F h z)
    (marks : ∀ h ∈ B, ∀ z ∈ S h, ∀ y ∈ S h, g h (z.1-y.1)=z.2-y.2)
    {T v : ℕ} (tp : 0<T) (vp : 0<v)
    (floor : (v:ℝ) ≤ trueGeneratorMass (η^4096*γ^2) ((T:ℝ)/Fintype.card (Fin (n+1) → ZMod p)) axes.length*
        Fintype.card (Fin (n+1) → ZMod p)) :
    ∃ (B' : Finset (Fin (n+1) → ZMod p))
      (M : List (Finset (Fin (n+1) → ZMod p) × ((Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ)))
      (o : Fin (n+1) → ZMod p) (Z₀ : (Fin (n+1) → ZMod p) → Finset (ZMod p)),
      B' ⊆ B ∧ B.card < B'.card+T ∧ (M.length:ℝ)*v*r^2 ≤ 1024*B.card ∧
      (∀ s ∈ M, v ≤ s.1.card ∧ (∀ e ∈ axes, FrequencyLines s.2 e s.1) ∧
        ∀ h ∈ s.1, h ∈ B ∧ s.2 h ∈ Λ h) ∧
      (∀ h ∈ B', ∀ χ ∈ Λ h, ∃ s ∈ M, h ∈ s.1 ∧ χ=s.2 h) ∧
      β*B'.card ≤ ∑ h ∈ B', ((Z₀ h).card:ℝ) ∧
      (∀ h ∈ B', ∀ z ∈ Z₀ h, ∀ U, (corner o h U,z) ∈ A) ∧
      ∀ h ∈ B', ∀ z ∈ Z₀ h, ∀ y ∈ Z₀ h, g h (z-y)=
        mixed (fun w => F w z) o h-mixed (fun w => F w y) o h := by
  classical
  let P := originalDictionaryPairs B Λ
  have label (h : Fin (n+1) → ZMod p) (χ : AddChar (ZMod p) ℂ) :
      (h,χ) ∈ P ↔ h ∈ B ∧ χ ∈ Λ h := mem_original_dictionary_pairs B Λ h χ
  obtain ⟨M,R,_,exception,cost,models,cover⟩ := cover_all_true_original_generator_axes A F u a b L hit P axes
    ep gp unit (fun x hx => visible x.1 ((label _ _).mp hx).1 x.2 ((label _ _).mp hx).2) tp vp floor
  let bad := R.image Prod.fst
  let B' := B \ bad
  have sub : B' ⊆ B := sdiff_subset
  have whole : B ⊆ B' ∪ bad := by
    intro h hh
    by_cases hb : h ∈ bad
    · exact mem_union_right _ hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hh,hb⟩)
  have close : B.card < B'.card+T :=
    ((card_le_card whole).trans (card_union_le _ _)).trans_lt (Nat.add_lt_add_left exception _)
  obtain ⟨o,Z₀,physical,corners,rows⟩ := anchored_true_row_differences A F B' S g β
    (fun h hh => mass h (sub hh)) (fun h hh => marks h (sub hh))
  refine ⟨B',M,o,Z₀,sub,close,original_dictionary_model_budget B Λ M.length v r 1024 rank cost,
    ?_,?_,physical,corners,rows⟩
  · intro s hs
    obtain ⟨sz,laws,sites⟩ := models s hs
    exact ⟨sz,laws,fun h hh => (label _ _).mp (sites h hh)⟩
  · intro h hh χ hc
    rcases cover (h,χ) ((label _ _).mpr ⟨sub hh,hc⟩) with missed|found
    · exact ((mem_sdiff.mp hh).2 (mem_image_of_mem Prod.fst missed)).elim
    · exact found

end E138Regularity.PhysicalProbeSampling
