import TenAxialPhysical
import TenNontriangularDeck
import PatternMultiplicity

namespace Erdos132.TenPhysicalProfile
open Finset
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ElevenAxialCharts (Hue Encodes hue tenTriangularWords)
open Erdos132.ElevenTemplateBudget
open Erdos132.TwelveTriangular (lengths TriangularFrame)
open OMA.S_erdos_132 (pairMultiplicity)

def counts (f : Hue → ℕ) : Counts := ⟨f 0,f 1,f 2,f 3,f 4⟩

def words : List Nat := [7096321662501520468245525679525,
  26722676627096501417758237773400,
  24664211841244668476867677339030,
  11645795623374204410515454682780,
  787190189248703531889189200430]

def deck (w : Nat) : Model :=
  let edge := fun i j : Fin 10 => Erdos132.PatternRestriction.label (hue w) i j
  ⟨counts (fun h => Fintype.card {p : Fin 10 × Fin 10 // p.1≠p.2 ∧ edge p.1 p.2=h}/2),
   List.ofFn fun i => counts (fun h => Fintype.card {j : Fin 10 // i≠j ∧ edge i j=h})⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 0
private theorem deck6 : deck 7096321662501520468245525679525=model6 := by decide +kernel
private theorem deck19 : deck 26722676627096501417758237773400=model19 := by decide +kernel
private theorem deck62 : deck 24664211841244668476867677339030=model62 := by decide +kernel
private theorem deck63 : deck 11645795623374204410515454682780=model63 := by decide +kernel
private theorem deck139 : deck 787190189248703531889189200430=model139 := by decide +kernel

theorem listed {w : Nat} (hw : w∈words) : deck w∈Nontriangular.models := by
  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  all_goals simp [Nontriangular.models,deck6,deck19,deck62,deck63,deck139]

noncomputable section
open scoped Classical

def HasProfile (A : Finset Plane) : Prop :=
  ∃ m ∈ Nontriangular.models, ∃ p : Fin 10 ≃ A, ∃ d : Hue ≃ lengths A,
    m.base=counts (fun h => pairMultiplicity A (d h).val) ∧
    m.rows=List.ofFn (fun i =>
      counts (fun h => (A.filter (fun z => dist (p i).val z=(d h).val)).card))

theorem profile_of_word {A : Finset Plane} {w : Nat} (hw : w∈words) (enc : Encodes A 10 w) :
    HasProfile A := by
  classical
  obtain ⟨p,d,edges⟩ := enc
  let value : Hue → ℝ := fun h => (d h).val^2
  have pos (h : Hue) : 0<(d h).val := by
    obtain ⟨⟨x,y⟩,he,eq⟩ := mem_image.mp (d h).property
    exact eq ▸ dist_pos.mpr (mem_offDiag.mp he).2.2
  have inj : Function.Injective value := by
    intro h k eq
    apply d.injective
    apply Subtype.ext
    exact (sq_eq_sq₀ (pos h).le (pos k).le).mp eq
  have sq (i j : Fin 10) (lt : i<j) : sqDist (p i).val (p j).val=value (hue w i j) :=
    congrArg (fun z : ℝ => z^2) (edges i j lt.ne)
  refine ⟨deck w,listed hw,p,d,?_,?_⟩
  · apply congrArg counts
    funext h
    exact (Erdos132.PatternMultiplicity.pair_count A p (hue w) value inj sq
      (pos h).le (rfl : (d h).val^2=value h)).symm
  · apply congrArg List.ofFn
    funext i
    apply congrArg counts
    funext h
    exact (Erdos132.PatternMultiplicity.row_count A p (hue w) value inj sq
      i (pos h) (rfl : (d h).val^2=value h)).symm

def allWords : List Nat := tenTriangularWords ++ words

/-- The nineteen ten-site words supply a physical equilateral frame or an
actual numbering with one of the five finite multiplicity-and-degree profiles. -/
theorem cases_of_word {A : Finset Plane} {w : Nat} (hw : w∈allWords) (enc : Encodes A 10 w) :
    TriangularFrame A ∨ HasProfile A := by
  rcases List.mem_append.mp hw with ht | hn
  · exact Or.inl (Erdos132.ElevenAxialCharts.frame_of_ten_subset (Subset.rfl) (le_refl _) ht enc)
  · exact Or.inr (profile_of_word hn enc)

end
end Erdos132.TenPhysicalProfile

#print axioms Erdos132.TenPhysicalProfile.cases_of_word
