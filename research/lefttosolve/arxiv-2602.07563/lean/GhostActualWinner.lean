import GhostPhysicalLaw
import GhostStatistic

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace WastlundGhostActualWinner

open WastlundAdaptiveRace WastlundGhostPhysicalLaw WastlundGhostDeletion WastlundGhostStatistic

variable {R C : Type*} [Fintype R] [Fintype C]

theorem simultaneous (a : ℝ) (ha : 0 < a) :
    ∀ᵐ v ∂WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1),
      ∀ F : Set (Finset (Edge R C)), F.Nonempty →
        ∃ s, uniqueBest F (fun r c => (v c).2 r) (fun c => (v c).1) s := by
  classical
  filter_upwards [actualDistinct (R := R) (C := C) a ha] with v hv
  intro F hF
  let T := Finset.univ.filter (fun s => s∈F)
  have hT : T.Nonempty := by
    obtain ⟨s,hs⟩ := hF
    exact ⟨s,by simp [T,hs]⟩
  obtain ⟨s,hs,hmin⟩ := T.exists_min_image (fun s => ∑ e ∈ s, flatten v e) hT
  have hb : best F (fun r c => (v c).2 r) (fun c => (v c).1) s :=
    ⟨by simpa [T] using hs, fun t ht => hmin t (by simp [T,ht])⟩
  refine ⟨s,hb,?_⟩
  intro t ht
  exact hv t s (le_antisymm (ht.2 s hb.1) (hb.2 t ht.1))

theorem priceInf {F : Set (Finset (Edge R C))} {w : R → C → ℝ} {x : C → ℝ}
    {s : Finset (Edge R C)} (hs : best F w x s) :
    sInf ((amount w x) '' F) = amount w x s := by
  apply IsLeast.csInf_eq
  refine ⟨⟨s,hs.1,rfl⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact hs.2 t ht

theorem recordedCost (a : ℝ) (ha : 0 < a) (z : ℂ) :
    ∀ᵐ v ∂WastlundAdaptiveRace.boardLaw C a (fun _ : R => 1),
      ∀ F : Set (Finset (Edge R C)), F.Nonempty →
        ∃ s, uniqueBest F (fun r c => (v c).2 r) (fun c => (v c).1) s ∧
          ∀ d, recorded F (fun r c => (v c).2 r) (fun c => (v c).1) z d =
            if (ghostColumns s).card = d then
              Complex.exp (z*Complex.ofReal (sInf ((amount (fun r c => (v c).2 r) (fun c => (v c).1)) '' F)))
            else 0 := by
  classical
  filter_upwards [simultaneous (R := R) (C := C) a ha] with v hv
  intro F hF
  obtain ⟨s,hs⟩ := hv F hF
  refine ⟨s,hs,?_⟩
  intro d
  split
  · rename_i hd
    rw [priceInf hs.1]
    exact onWinner z hs hd
  · rename_i hd
    apply absent
    rintro ⟨t,ht,hc⟩
    exact hd ((congrArg (fun q => (ghostColumns q).card) (uniqueEq hs ht)).trans hc)

end WastlundGhostActualWinner
