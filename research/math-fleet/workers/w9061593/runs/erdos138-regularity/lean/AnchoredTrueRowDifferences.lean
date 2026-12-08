import AnchorTrueOriginalCharts

open scoped BigOperators
open Finset Classical E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- A common physical origin realizes the positive row mass together with
all the exact original marked differences on each resulting height fiber. -/
theorem anchored_true_row_differences {G Z V : Type*} [Fintype G] [AddCommGroup G]
    [AddCommGroup Z] [AddCommGroup V] {m : ℕ} (A : Finset ((Fin m → G) × Z))
    (F : (Fin m → G) → Z → V) (B : Finset (Fin m → G)) (S : (Fin m → G) → Finset (Z × V))
    (g : (Fin m → G) → Z → V) (b : ℝ)
    (mass : ∀ h ∈ B, b ≤ ∑ k ∈ S h, originalMarkWeight A F h k)
    (agree : ∀ h ∈ B, ∀ k ∈ S h, ∀ l ∈ S h, g h (k.1-l.1)=k.2-l.2) :
    ∃ (a : Fin m → G) (Z₀ : (Fin m → G) → Finset Z), b*B.card ≤ ∑ h ∈ B, ((Z₀ h).card:ℝ) ∧
      (∀ h ∈ B, ∀ z ∈ Z₀ h, ∀ U, (corner a h U,z) ∈ A) ∧
      ∀ h ∈ B, ∀ z ∈ Z₀ h, ∀ y ∈ Z₀ h, g h (z-y)=
        mixed (fun w => F w z) a h-mixed (fun w => F w y) a h := by
  classical
  obtain ⟨a,anchors⟩ := anchor_true_original_charts A F B S
  let Z₀ (h : Fin m → G) := (fixedOriginAtoms A F a h (S h)).image Prod.fst
  have trueSite (h : Fin m → G) (z : Z) (hz : z ∈ Z₀ h) := fixed_original_chart_site A F a h (S h) z hz
  refine ⟨a,Z₀,?_,fun h _ z hz => (trueSite h z hz).1,?_⟩
  · calc
      _ = ∑ _h ∈ B, b := by simp [mul_comm]
      _ ≤ _ := (sum_le_sum (fun h hh => mass h hh)).trans anchors
  · intro h hh z hz y hy
    exact agree h hh _ (trueSite h z hz).2 _ (trueSite h y hy).2

end E138Regularity.PhysicalProbeSampling
