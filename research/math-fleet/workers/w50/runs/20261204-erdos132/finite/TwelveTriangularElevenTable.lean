import TwelveTriangularTable

namespace Erdos132.TwelveTriangular
namespace Eleven
open Finset

def deficient (a b : Site) : Finset (Finset Site) :=
  ((room a b).powersetCard (11-(required a b).card)).filter (fun E =>
    fits (E ∪ required a b) ∧ ¬18≤multiplicity (E ∪ required a b) 3)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem row0 : ∀ b : Site, (0 : Site)<b → level 0 b=27 → deficient 0 b=∅ := by decide +kernel
private theorem row1 : ∀ b : Site, (1 : Site)<b → level 1 b=27 → deficient 1 b=∅ := by decide +kernel
private theorem row2 : ∀ b : Site, (2 : Site)<b → level 2 b=27 → deficient 2 b=∅ := by decide +kernel
private theorem row3 : ∀ b : Site, (3 : Site)<b → level 3 b=27 → deficient 3 b=∅ := by decide +kernel
private theorem row4 : ∀ b : Site, (4 : Site)<b → level 4 b=27 → deficient 4 b=∅ := by decide +kernel
private theorem row5 : ∀ b : Site, (5 : Site)<b → level 5 b=27 → deficient 5 b=∅ := by decide +kernel
private theorem row6 : ∀ b : Site, (6 : Site)<b → level 6 b=27 → deficient 6 b=∅ := by decide +kernel
private theorem row7 : ∀ b : Site, (7 : Site)<b → level 7 b=27 → deficient 7 b=∅ := by decide +kernel
private theorem row8 : ∀ b : Site, (8 : Site)<b → level 8 b=27 → deficient 8 b=∅ := by decide +kernel
private theorem row9 : ∀ b : Site, (9 : Site)<b → level 9 b=27 → deficient 9 b=∅ := by decide +kernel
private theorem row10 : ∀ b : Site, (10 : Site)<b → level 10 b=27 → deficient 10 b=∅ := by decide +kernel
private theorem row11 : ∀ b : Site, (11 : Site)<b → level 11 b=27 → deficient 11 b=∅ := by decide +kernel
private theorem row12 : ∀ b : Site, (12 : Site)<b → level 12 b=27 → deficient 12 b=∅ := by decide +kernel
private theorem row13 : ∀ b : Site, (13 : Site)<b → level 13 b=27 → deficient 13 b=∅ := by decide +kernel
private theorem row14 : ∀ b : Site, (14 : Site)<b → level 14 b=27 → deficient 14 b=∅ := by decide +kernel
private theorem row15 : ∀ b : Site, (15 : Site)<b → level 15 b=27 → deficient 15 b=∅ := by decide +kernel
private theorem row16 : ∀ b : Site, (16 : Site)<b → level 16 b=27 → deficient 16 b=∅ := by decide +kernel
private theorem row17 : ∀ b : Site, (17 : Site)<b → level 17 b=27 → deficient 17 b=∅ := by decide +kernel
private theorem row18 : ∀ b : Site, (18 : Site)<b → level 18 b=27 → deficient 18 b=∅ := by decide +kernel
private theorem row19 : ∀ b : Site, (19 : Site)<b → level 19 b=27 → deficient 19 b=∅ := by decide +kernel
private theorem row20 : ∀ b : Site, (20 : Site)<b → level 20 b=27 → deficient 20 b=∅ := by decide +kernel
private theorem row21 : ∀ b : Site, (21 : Site)<b → level 21 b=27 → deficient 21 b=∅ := by decide +kernel
private theorem row22 : ∀ b : Site, (22 : Site)<b → level 22 b=27 → deficient 22 b=∅ := by decide +kernel
private theorem row23 : ∀ b : Site, (23 : Site)<b → level 23 b=27 → deficient 23 b=∅ := by decide +kernel
private theorem row24 : ∀ b : Site, (24 : Site)<b → level 24 b=27 → deficient 24 b=∅ := by decide +kernel
private theorem row25 : ∀ b : Site, (25 : Site)<b → level 25 b=27 → deficient 25 b=∅ := by decide +kernel
private theorem row26 : ∀ b : Site, (26 : Site)<b → level 26 b=27 → deficient 26 b=∅ := by decide +kernel

theorem no_deficient (a b : Site) (lt : a<b) (diam : level a b=27) : deficient a b=∅ := by
  fin_cases a
  · exact row0 b lt diam
  · exact row1 b lt diam
  · exact row2 b lt diam
  · exact row3 b lt diam
  · exact row4 b lt diam
  · exact row5 b lt diam
  · exact row6 b lt diam
  · exact row7 b lt diam
  · exact row8 b lt diam
  · exact row9 b lt diam
  · exact row10 b lt diam
  · exact row11 b lt diam
  · exact row12 b lt diam
  · exact row13 b lt diam
  · exact row14 b lt diam
  · exact row15 b lt diam
  · exact row16 b lt diam
  · exact row17 b lt diam
  · exact row18 b lt diam
  · exact row19 b lt diam
  · exact row20 b lt diam
  · exact row21 b lt diam
  · exact row22 b lt diam
  · exact row23 b lt diam
  · exact row24 b lt diam
  · exact row25 b lt diam
  · exact row26 b lt diam

/-- Every compatible eleven-site set in a diameter lens has at least eighteen shortest pairs. -/
theorem short_count {S : Finset Site} (size : S.card=11) (good : fits S)
    (a b : Site) (lt : a<b) (diam : level a b=27) (sub : required a b ⊆ S) :
    18≤multiplicity S 3 := by
  have inside : S⊆lens a b := by
    intro i hi
    have ha : a∈required a b := by simp [required]
    have hb : b∈required a b := by simp [required]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,good _ (sub ha) i hi,good _ (sub hb) i hi⟩
  let E := S \ required a b
  have pieces : E∪required a b=S := Finset.sdiff_union_of_subset sub
  have upper : E⊆room a b := by
    intro i he
    obtain ⟨hi,omit⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨inside hi,omit⟩
  have count : E.card=11-(required a b).card := by
    dsimp only [E]
    rw [Finset.card_sdiff_of_subset sub,size]
  have eligible : E∈(room a b).powersetCard (11-(required a b).card) :=
    Finset.mem_powersetCard.mpr ⟨upper,count⟩
  by_contra bad
  have hit : E∈deficient a b := Finset.mem_filter.mpr ⟨eligible,by
    rw [pieces]
    exact ⟨good,bad⟩⟩
  rw [no_deficient a b lt diam] at hit
  exact Finset.notMem_empty _ hit

end Eleven
end Erdos132.TwelveTriangular
#print axioms Erdos132.TwelveTriangular.Eleven.no_deficient
#print axioms Erdos132.TwelveTriangular.Eleven.short_count
