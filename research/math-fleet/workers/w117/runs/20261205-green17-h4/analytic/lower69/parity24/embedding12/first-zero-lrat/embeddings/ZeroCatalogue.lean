import Catalogue26
import ZeroShape0Root
import ZeroShape1Root
import ZeroShape2Root
import ZeroShape3Root

namespace Green17ZeroCatalogue
open Green17Embed12 Green17Embed12.Catalogue

private theorem mir16 : ∀i : Fin 139,
    decide (i.val∈mirror Green17ZeroShape0.points)=decide (i.val∈Green17ZeroShape1.points) := by decide +kernel
private theorem mir17 : ∀i : Fin 139,
    decide (i.val∈mirror Green17ZeroShape2.points)=decide (i.val∈Green17ZeroShape3.points) := by decide +kernel

theorem both_original_orientations :
    ∀p∈[Green17ZeroShape0.points,Green17ZeroShape2.points], Excluded p ∧ Excluded (mirror p) := by
  intro p mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · refine ⟨Green17ZeroShape0.excluded,?_⟩
    intro f model pin
    exact Green17ZeroShape1.excluded f model (fun i hi => (pin i hi).trans (mir16 ⟨i,hi⟩))
  · refine ⟨Green17ZeroShape2.excluded,?_⟩
    intro f model pin
    exact Green17ZeroShape3.excluded f model (fun i hi => (pin i hi).trans (mir17 ⟨i,hi⟩))

#print axioms both_original_orientations
end Green17ZeroCatalogue
