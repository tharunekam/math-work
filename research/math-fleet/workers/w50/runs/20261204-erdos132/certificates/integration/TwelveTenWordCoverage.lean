import TenStarGeometry
import TwelveElevenFiveTypes

namespace Erdos132.TenPhysicalProfile
open Finset
open Erdos132.PlanarGram (Plane)
open Erdos132.ElevenAxialCharts (Encodes extend_frame)
open Erdos132.TwelveTriangular (lengths lengths_mono ElevenFiveTypes TriangularFrame)
open OMA.S_erdos_132 (rareDistances)
noncomputable section
open scoped Classical

/-- Every ten-site five-distance set has a relabelling by one of the nineteen
specified packed words. This is the sole classification input. -/
def TenWordCoverage : Prop :=
  ∀ C : Finset Plane, C.card=10 → (lengths C).card=5 → ∃ w∈allWords, Encodes C 10 w

theorem eleven_of_ten_word_coverage (cover : TenWordCoverage) : ElevenFiveTypes := by
  classical
  intro A size five
  have ten (z : Plane) (hz : z∈A) : (A.erase z).card=10 := by
    rw [card_erase_of_mem hz,size]
  have kept (z : Plane) (hz : z∈A) : lengths (A.erase z)=lengths A := by
    apply eq_of_subset_of_card_le (lengths_mono (erase_subset z A))
    rw [five]
    exact (Erdos132.NineTenComplete.nine_and_ten.2 _ (ten z hz)).1
  have cases (z : Plane) (hz : z∈A) : TriangularFrame (A.erase z) ∨ HasProfile (A.erase z) := by
    obtain ⟨w,hw,enc⟩ := cover _ (ten z hz) (by rw [kept z hz,five])
    exact cases_of_word hw enc
  by_cases framed : ∃ z∈A, TriangularFrame (A.erase z)
  · obtain ⟨z,hz,frame⟩ := framed
    right
    exact extend_frame (erase_subset z A) (by rw [kept z hz]) frame
  · left
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<A.card by omega)
    apply regular_of_profiles hz kept
    intro x hx
    exact (cases x hx).resolve_left (fun tri => framed ⟨x,hx,tri⟩)

/-- The original twelve-point lower bound follows from the ten-point
five-distance classification. No eleven-point catalogue is assumed. -/
theorem twelve_of_ten_word_coverage (cover : TenWordCoverage) (A : Finset Plane)
    (size : A.card=12) : 2≤(rareDistances A).card :=
  Erdos132.TwelveTriangular.twelve_of_eleven_five_types (eleven_of_ten_word_coverage cover) A size

end
end Erdos132.TenPhysicalProfile

#print axioms Erdos132.TenPhysicalProfile.twelve_of_ten_word_coverage
