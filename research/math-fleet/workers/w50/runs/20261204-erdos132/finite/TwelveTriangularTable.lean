import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace Erdos132.TwelveTriangular
abbrev Site := Fin 27
abbrev Code := Fin 6
abbrev UV := ℤ × ℤ

def palette : Code → ℤ := ![0,1,3,4,7,9]
def fromCodes (a b c : Code) : UV :=
  (1+palette a-palette b,1+palette a-palette c)
def q (p : UV) : ℤ := p.1^2-p.1*p.2+p.2^2
def coords : Site → UV := ![(0,0),(2,1),(1,2),(1,-1),(-1,1),(-1,-2),(-2,-1),(3,3),(3,0),(0,3),(0,-3),(-3,0),(-3,-3),(4,2),(2,4),(2,-2),(-2,2),(-2,-4),(-4,-2),(5,4),(5,1),(4,5),(4,-1),(1,5),(-1,4),(6,3),(3,6)]

def level (i j : Site) : ℤ :=
  q ((coords i).1-(coords j).1,(coords i).2-(coords j).2)
def possible (d : ℤ) : Prop := d∈[0,3,9,12,21,27]
instance (d : ℤ) : Decidable (possible d) := by unfold possible; infer_instance
def fits (S : Finset Site) : Prop := ∀ i∈S,∀ j∈S,possible (level i j)
instance (S : Finset Site) : Decidable (fits S) := by unfold fits; infer_instance

def multiplicity (S : Finset Site) (d : ℤ) : ℕ :=
  (S.offDiag.filter (fun e => level e.1 e.2=d)).card/2
def histogram (S : Finset Site) : List ℕ := [3,9,12,21,27].map (multiplicity S)
def expected : List ℕ := [24,15,12,12,3]
def required (a b : Site) : Finset Site := {0,1,2,a,b}
def lens (a b : Site) : Finset Site :=
  Finset.univ.filter (fun i => possible (level a i) ∧ possible (level b i))
def room (a b : Site) : Finset Site := lens a b \ required a b
def refutations (a b : Site) : Finset (Finset Site) :=
  ((room a b).powersetCard (12-(required a b).card)).filter (fun E =>
    fits (E ∪ required a b) ∧ histogram (E ∪ required a b)≠expected)

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem coordinate_lookup : ∀ a b c : Code,
    q (fromCodes a b c)=3*palette a → ∃ i : Site, coords i=fromCodes a b c := by decide +kernel

theorem distinct_coords : Function.Injective coords := by
  exact (by decide +kernel : ∀ i j : Site, coords i=coords j → i=j)

theorem level_comm (i j : Site) : level i j=level j i := by
  simp only [level,q]
  ring

private theorem row0 : ∀ b : Site, (0 : Site)<b → level 0 b=27 → refutations 0 b=∅ := by decide +kernel
private theorem row1 : ∀ b : Site, (1 : Site)<b → level 1 b=27 → refutations 1 b=∅ := by decide +kernel
private theorem row2 : ∀ b : Site, (2 : Site)<b → level 2 b=27 → refutations 2 b=∅ := by decide +kernel
private theorem row3 : ∀ b : Site, (3 : Site)<b → level 3 b=27 → refutations 3 b=∅ := by decide +kernel
private theorem row4 : ∀ b : Site, (4 : Site)<b → level 4 b=27 → refutations 4 b=∅ := by decide +kernel
private theorem row5 : ∀ b : Site, (5 : Site)<b → level 5 b=27 → refutations 5 b=∅ := by decide +kernel
private theorem row6 : ∀ b : Site, (6 : Site)<b → level 6 b=27 → refutations 6 b=∅ := by decide +kernel
private theorem row7 : ∀ b : Site, (7 : Site)<b → level 7 b=27 → refutations 7 b=∅ := by decide +kernel
private theorem row8 : ∀ b : Site, (8 : Site)<b → level 8 b=27 → refutations 8 b=∅ := by decide +kernel
private theorem row9 : ∀ b : Site, (9 : Site)<b → level 9 b=27 → refutations 9 b=∅ := by decide +kernel
private theorem row10 : ∀ b : Site, (10 : Site)<b → level 10 b=27 → refutations 10 b=∅ := by decide +kernel
private theorem row11 : ∀ b : Site, (11 : Site)<b → level 11 b=27 → refutations 11 b=∅ := by decide +kernel
private theorem row12 : ∀ b : Site, (12 : Site)<b → level 12 b=27 → refutations 12 b=∅ := by decide +kernel
private theorem row13 : ∀ b : Site, (13 : Site)<b → level 13 b=27 → refutations 13 b=∅ := by decide +kernel
private theorem row14 : ∀ b : Site, (14 : Site)<b → level 14 b=27 → refutations 14 b=∅ := by decide +kernel
private theorem row15 : ∀ b : Site, (15 : Site)<b → level 15 b=27 → refutations 15 b=∅ := by decide +kernel
private theorem row16 : ∀ b : Site, (16 : Site)<b → level 16 b=27 → refutations 16 b=∅ := by decide +kernel
private theorem row17 : ∀ b : Site, (17 : Site)<b → level 17 b=27 → refutations 17 b=∅ := by decide +kernel
private theorem row18 : ∀ b : Site, (18 : Site)<b → level 18 b=27 → refutations 18 b=∅ := by decide +kernel
private theorem row19 : ∀ b : Site, (19 : Site)<b → level 19 b=27 → refutations 19 b=∅ := by decide +kernel
private theorem row20 : ∀ b : Site, (20 : Site)<b → level 20 b=27 → refutations 20 b=∅ := by decide +kernel
private theorem row21 : ∀ b : Site, (21 : Site)<b → level 21 b=27 → refutations 21 b=∅ := by decide +kernel
private theorem row22 : ∀ b : Site, (22 : Site)<b → level 22 b=27 → refutations 22 b=∅ := by decide +kernel
private theorem row23 : ∀ b : Site, (23 : Site)<b → level 23 b=27 → refutations 23 b=∅ := by decide +kernel
private theorem row24 : ∀ b : Site, (24 : Site)<b → level 24 b=27 → refutations 24 b=∅ := by decide +kernel
private theorem row25 : ∀ b : Site, (25 : Site)<b → level 25 b=27 → refutations 25 b=∅ := by decide +kernel
private theorem row26 : ∀ b : Site, (26 : Site)<b → level 26 b=27 → refutations 26 b=∅ := by decide +kernel

theorem no_refutations (a b : Site) (lt : a<b) (diam : level a b=27) : refutations a b=∅ := by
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

/-- Counting all compatible sets in the two diameter disks gives the full
unordered-pair histogram, with the three equilateral anchors fixed. -/
theorem profile_of_diameter {S : Finset Site} (size : S.card=12) (good : fits S)
    (a b : Site) (lt : a<b) (diam : level a b=27) (sub : required a b ⊆ S) :
    histogram S=expected := by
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
  have count : E.card=12-(required a b).card := by
    dsimp only [E]
    rw [Finset.card_sdiff_of_subset sub,size]
  have eligible : E∈(room a b).powersetCard (12-(required a b).card) :=
    Finset.mem_powersetCard.mpr ⟨upper,count⟩
  by_contra bad
  have hit : E∈refutations a b := Finset.mem_filter.mpr ⟨eligible,by
    rw [pieces]
    exact ⟨good,bad⟩⟩
  rw [no_refutations a b lt diam] at hit
  exact Finset.notMem_empty _ hit

end Erdos132.TwelveTriangular
#print axioms Erdos132.TwelveTriangular.coordinate_lookup
#print axioms Erdos132.TwelveTriangular.distinct_coords
#print axioms Erdos132.TwelveTriangular.no_refutations
#print axioms Erdos132.TwelveTriangular.profile_of_diameter
