import FinitePaletteCensus
import PackedTriangle

namespace Erdos132.EqualityPattern

open Finset
open Erdos132.PackedTriangle (Edge)
open Erdos132.ThirteenCuts (Vertex colour)
open Erdos132.ExtensionCensus (Plane Encoding rareCount)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

def code (word : ℕ) (e : Edge) : ℕ := colour word e.val.1 e.val.2
noncomputable def radius (f : Vertex ↪ Plane) (e : Edge) : ℝ :=
  dist (f e.val.1) (f e.val.2)

/-- The physical realization can be specified entirely by the equality
relation on its 78 distances. It supplies an injective real palette even
when some octal labels are absent. -/
theorem palette_of_pattern (word : ℕ) (f : Vertex ↪ Plane)
    (pattern : ∀ e g : Edge, code word e = code word g ↔ radius f e = radius f g) :
    ∃ length : ℕ ↪ ℝ, ∀ e : Edge, radius f e = length (code word e) := by
  classical
  let occurs (i : ℕ) := ∃ e : Edge, code word e = i
  let ceiling : ℝ := ∑ e : Edge, radius f e
  have bound (e : Edge) : radius f e ≤ ceiling :=
    single_le_sum (fun (g : Edge) _ => (show 0 ≤ radius f g from dist_nonneg)) (mem_univ e)
  let value (n : ℕ) : ℝ :=
    if h : occurs n then radius f (Classical.choose h) else ceiling + (n : ℝ) + 1
  have seen (n : ℕ) (h : occurs n) : value n = radius f (Classical.choose h) := by
    simp only [value,dif_pos h]
  have absent (n : ℕ) (h : ¬occurs n) : value n = ceiling + (n : ℝ) + 1 := by
    simp only [value,dif_neg h]
  have inj : Function.Injective value := by
    intro i j eq
    by_cases hi : occurs i
    · by_cases hj : occurs j
      · rw [seen i hi,seen j hj] at eq
        exact (Classical.choose_spec hi).symm.trans
          (((pattern _ _).mpr eq).trans (Classical.choose_spec hj))
      · rw [seen i hi,absent j hj] at eq
        have b := bound (Classical.choose hi)
        have h : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
        linarith
    · by_cases hj : occurs j
      · rw [absent i hi,seen j hj] at eq
        have b := bound (Classical.choose hj)
        have h : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
        linarith
      · rw [absent i hi,absent j hj] at eq
        have h : (i : ℝ) = (j : ℝ) := by linarith
        exact_mod_cast h
  refine ⟨⟨value,inj⟩,?_⟩
  intro e
  have h : occurs (code word e) := ⟨e,rfl⟩
  change radius f e = value (code word e)
  rw [seen _ h]
  exact (pattern _ _).mp (Classical.choose_spec h).symm

theorem encoding (word k : ℕ) (f : Vertex ↪ Plane)
    (pattern : ∀ e g : Edge, code word e = code word g ↔ radius f e = radius f g) :
    Nonempty (Encoding (univ.map f) 13 k word) := by
  obtain ⟨length,measured⟩ := palette_of_pattern word f pattern
  exact ⟨Erdos132.ExtensionCensus.ofRealization word k f length
    (fun i j h => measured ⟨(i,j),h⟩)⟩

/-- A checked word transfers from its abstract edge-equality pattern.
No indexing of the actual physical palette has to be chosen. -/
theorem three_rare {word k : ℕ} (f : Vertex ↪ Plane)
    (pattern : ∀ e g : Edge, code word e = code word g ↔ radius f e = radius f g)
    (checked : 3 ≤ rareCount 13 k word) : 3 ≤ (rareDistances (univ.map f)).card := by
  obtain ⟨data⟩ := encoding word k f pattern
  exact checked.trans (Erdos132.ExtensionCensus.frequency_transport data)

end Erdos132.EqualityPattern
#print axioms Erdos132.EqualityPattern.palette_of_pattern
#print axioms Erdos132.EqualityPattern.encoding
#print axioms Erdos132.EqualityPattern.three_rare
