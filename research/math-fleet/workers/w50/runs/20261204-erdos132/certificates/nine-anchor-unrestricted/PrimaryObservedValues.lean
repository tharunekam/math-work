import PhysicalPrimaryCatalogue

namespace Erdos132.PhysicalPrimaryCatalogue
open Erdos132.PatternRestriction (Colouring Embedding label)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (colour)

/-- A word claims only the colours which actually occur on a strict upper edge. -/
def Observed {n k : ℕ} [NeZero k] (word : ℕ) : Prop :=
  ∀ h : Fin k, ∃ i j : Fin n, i<j ∧ colour (k:=k) word i j=h

instance {n k : ℕ} [NeZero k] (word : ℕ) : Decidable (@Observed n k _ word) :=
  inferInstanceAs (Decidable (∀ h : Fin k, ∃ i j : Fin n, i<j ∧ colour (k:=k) word i j=h))

/-- Recover unique positive real squared lengths from an equality-only physical
word. No labels or coordinates are supplied by a numerical number-field model. -/
theorem parameters {n k : ℕ} [NeZero k] {B : Finset Plane} (q : Fin n ≃ B) {word : ℕ}
    (all_used : Observed (n:=n) (k:=k) word) (shape : Measured (k:=k) q word) :
    ∃ x : Fin k → ℝ, Function.Injective x ∧ (∀ h, 0 < x h) ∧
    ∀ i j : Fin n, i<j → sqDist (q i).val (q j).val=x (colour (k:=k) word i j) := by
  classical
  choose a b hab seen using all_used
  let x (h : Fin k) := sqDist (q (a h)).val (q (b h)).val
  refine ⟨x,?_,?_,?_⟩
  · intro h e eq
    have same := (shape (a h) (b h) (a e) (b e) (hab h) (hab e)).mp eq
    simpa only [seen] using same
  · intro h
    have distinct : (q (a h)).val ≠ (q (b h)).val :=
      fun equal => (hab h).ne (q.injective (Subtype.ext equal))
    have d := dist_pos.mpr distinct
    change 0 < dist (q (a h)).val (q (b h)).val ^ 2
    exact pow_pos d 2
  · intro i j ij
    let h := colour (k:=k) word i j
    exact (shape i j (a h) (b h) ij (hab h)).mpr (seen h).symm

/-- Equality of edge labels alone determines the palette injection once each
source hue occurs on an edge. This accommodates all unused target hues. -/
theorem embedding_of_equalities {m n a b : ℕ} (c : Colouring m a) (d : Colouring n b)
    (v : Fin m ↪ Fin n)
    (used : ∀ h : Fin a, ∃ i j : Fin m, i≠j ∧ label c i j=h)
    (same : ∀ i j k l : Fin m, i≠j → k≠l →
      (label d (v i) (v j)=label d (v k) (v l) ↔ label c i j=label c k l)) :
    Nonempty (Embedding c d) := by
  classical
  choose anchorLeft anchorRight apart sample using used
  let f (h : Fin a) := label d (v (anchorLeft h)) (v (anchorRight h))
  have hf : Function.Injective f := by
    intro h e equal
    have eq := (same (anchorLeft h) (anchorRight h) (anchorLeft e) (anchorRight e) (apart h) (apart e)).mp equal
    simpa only [sample] using eq
  refine ⟨⟨v,⟨f,hf⟩,?_⟩⟩
  intro i j different
  let h := label c i j
  exact (same i j (anchorLeft h) (anchorRight h) different (apart h)).mpr (sample h).symm

end Erdos132.PhysicalPrimaryCatalogue
#print axioms Erdos132.PhysicalPrimaryCatalogue.parameters
#print axioms Erdos132.PhysicalPrimaryCatalogue.embedding_of_equalities
