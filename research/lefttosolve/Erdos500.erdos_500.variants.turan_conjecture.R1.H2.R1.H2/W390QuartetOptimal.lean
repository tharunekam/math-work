import W390QuartetTests
import W390SevenObstruction

/-! Sharp number of nonpivot quartet tests that exclude the prescribed link. -/

namespace W390QuartetOptimal

open W390QuartetTests W390SevenObstruction W390SevenPattern
open W390SplitLink (Legal)
open W390FaceLaw (bit)

private theorem host_count (G : Host) (uniform : G ⊆ Finset.univ.powersetCard 3)
    (a b c d : Fin 8) (card : ({a,b,c,d} : Finset (Fin 8)).card = 4) :
    (G.hypergraphInduce {a,b,c,d}).card =
      (bit G a b c : ℕ) + bit G a b d + bit G a c d + bit G b c d := by
  classical
  let f : Fin 4 → Fin 8 := ![a,b,c,d]
  have four : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  have image : Finset.univ.image f = {a,b,c,d} := by
    calc
      Finset.univ.image f = ({0,1,2,3} : Finset (Fin 4)).image f := by rw [four]
      _ = {f 0,f 1,f 2,f 3} := by simp only [Finset.image_insert, Finset.image_singleton]
      _ = _ := rfl
  have inj : Set.InjOn f (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)) :=
    Finset.card_image_iff.mp (calc
      (Finset.univ.image f).card = ({a,b,c,d} : Finset (Fin 8)).card := congrArg Finset.card image
      _ = 4 := card
      _ = (Finset.univ : Finset (Fin 4)).card := by decide)
  calc
    (G.hypergraphInduce {a,b,c,d}).card =
        (G.hypergraphInduce (Finset.univ.image f)).card := by rw [image]
    _ = ((W390Clone.pull f G).hypergraphInduce Finset.univ).card :=
      (W390Clone.induced_card_of_injOn f G uniform _ inj).symm
    _ = _ := W390FaceLaw.pull_four_count G f

private theorem pivot_card : ∀ i j k : Fin 7, i < j → j < k →
    ({0,i.succ,j.succ,k.succ} : Finset (Fin 8)).card = 4 := by decide +kernel

private theorem outer_card : ∀ i j k l : Fin 7, i < j → j < k → k < l →
    ({i.succ,j.succ,k.succ,l.succ} : Finset (Fin 8)).card = 4 := by decide +kernel

theorem nine_quartets_exclude (G : Host) (fit : FitsPivot G) :
    ¬ ∀ Q ∈ coreQuartets, Legal ((G.hypergraphInduce (liftSet Q)).card) := by
  intro pass
  obtain ⟨uniform, trace, pivot⟩ := fit
  apply impossible_at (e := bit G) 0 Fin.succ
  · intro i j k hij hjk
    have card := pivot_card i j k hij hjk
    rw [← host_count G uniform 0 i.succ j.succ k.succ card]
    exact pivot _ (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card⟩)
      (Finset.mem_insert_self _ _)
  · intro i j k l hij hjk hkl member
    rw [← host_count G uniform i.succ j.succ k.succ l.succ (outer_card i j k l hij hjk hkl)]
    simpa only [liftSet, Finset.image_insert, Finset.image_singleton] using pass _ member
  · intro i j _
    by_cases h : ({i,j} : Finset (Fin 7)) ∈ patternEdges
    · simp [bit, h, (trace i j).mpr h]
    · have absent : ({0,i.succ,j.succ} : Finset (Fin 8)) ∉ G := fun he => h ((trace i j).mp he)
      simp [bit, h, absent]

/-- A family of nonpivot quartets excludes every three-uniform realization
of the prescribed pivot trace that already passes all pivot quartets. -/
def Excludes (T : Tests) : Prop :=
  T ⊆ (Finset.univ : Finset (Fin 7)).powersetCard 4 ∧
  ∀ G : Host, FitsPivot G → ¬ ∀ Q ∈ T, Legal ((G.hypergraphInduce (liftSet Q)).card)

/-- The least number of nonpivot tests is exactly nine. -/
theorem minimum_test_count :
    IsLeast {n : ℕ | ∃ T : Tests, Excludes T ∧ T.card = n} 9 := by
  constructor
  · exact ⟨coreQuartets, ⟨by decide +kernel, nine_quartets_exclude⟩, by decide +kernel⟩
  · rintro n ⟨T, ⟨quartets, rejects⟩, rfl⟩
    by_contra! small
    obtain ⟨G, fit, passes⟩ := eight_quartets_are_compatible T quartets (by omega)
    exact rejects G fit passes

end W390QuartetOptimal
