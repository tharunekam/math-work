import Mathlib

namespace Erdos132.VerticalLineFactors

abbrev Pair := ℝ × ℝ

noncomputable def factors (X Y : Finset ℝ) (w : ℝ) : Finset Pair :=
  (X ×ˢ Y).filter fun e => e.1*e.2=w

def encode (e : Pair) : Pair := (e.1-e.2,e.1+e.2)

theorem encode_injective : Function.Injective encode := by
  intro e f same
  have diff : e.1-e.2=f.1-f.2 := congrArg Prod.fst same
  have sum : e.1+e.2=f.1+f.2 := congrArg Prod.snd same
  exact Prod.ext (by linarith) (by linarith)

theorem product_count (E : Finset Pair) (X Y : Finset ℝ) (w : ℝ)
    (boxes : ∀ e ∈ E, e.1-e.2 ∈ X ∧ e.1+e.2 ∈ Y)
    (law : ∀ e ∈ E, e.1^2-e.2^2=w) : E.card ≤ (factors X Y w).card := by
  classical
  apply Finset.card_le_card_of_injOn encode
  · intro e he
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr (boxes e he),?_⟩
    change (e.1-e.2)*(e.1+e.2)=w
    nlinarith only [law e he]
  · exact encode_injective.injOn

noncomputable def rowMatches (B : Finset ℝ) (a h b k : ℝ) : Finset Pair :=
  (B ×ˢ B).filter fun q => (q.1-a)^2+h^2=(q.2-b)^2+k^2

def rowCode (a b : ℝ) (e : Pair) : Pair := encode (e.1-a,e.2-b)

theorem row_code_injective (a b : ℝ) : Function.Injective (rowCode a b) := by
  intro e f h
  have h' := encode_injective h
  have x : e.1-a=f.1-a := congrArg Prod.fst h'
  have y : e.2-b=f.2-b := congrArg Prod.snd h'
  exact Prod.ext (by linarith) (by linarith)

theorem observer_count (B X Y : Finset ℝ) (a h b k : ℝ)
    (boxes : ∀ e ∈ rowMatches B a h b k,
      (e.1-a)-(e.2-b) ∈ X ∧ (e.1-a)+(e.2-b) ∈ Y) :
    (rowMatches B a h b k).card ≤ (factors X Y (k^2-h^2)).card := by
  classical
  apply Finset.card_le_card_of_injOn (rowCode a b)
  · intro e he
    have equal := (Finset.mem_filter.mp he).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr (boxes e he),?_⟩
    change ((e.1-a)-(e.2-b))*((e.1-a)+(e.2-b))=k^2-h^2
    nlinarith only [equal]
  · exact (row_code_injective a b).injOn

noncomputable def offsetHits (L Z : Finset ℝ) (v : ℝ) : Finset Pair :=
  (L ×ˢ Z).filter fun e => e.1^2=e.2^2+v^2

theorem offset_count (L Z X Y : Finset ℝ) (v : ℝ)
    (boxes : ∀ e ∈ offsetHits L Z v, e.1-e.2 ∈ X ∧ e.1+e.2 ∈ Y) :
    (offsetHits L Z v).card ≤ (factors X Y (v^2)).card := by
  apply product_count _ _ _ _ boxes
  intro e he
  have h := (Finset.mem_filter.mp he).2
  linarith only [h]

#print axioms encode_injective
#print axioms product_count
#print axioms row_code_injective
#print axioms observer_count
#print axioms offset_count

end Erdos132.VerticalLineFactors
