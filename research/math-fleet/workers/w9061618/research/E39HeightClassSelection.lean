import E39OneSidedDeletion
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

namespace DenseSidon.MixedRadix.PrimeReconstruction

/-- One color class of a finite cohort has at least the average cardinality,
in denominator-cleared integer form. -/
theorem heavy_class (S : Finset ℕ) (color : ℕ → ℕ) (m : ℕ) (pos : 0<m)
    (bounded : ∀ p∈S, color p<m) :
    ∃ t<m, S.card ≤ m*(S.filter fun p => color p=t).card := by
  classical
  let T:=Finset.range m
  let w (t : ℕ):=(S.filter fun p => color p=t).card
  have nonempty : T.Nonempty := ⟨0,Finset.mem_range.mpr pos⟩
  obtain ⟨t,ht,maximal⟩ := Finset.exists_max_image T w nonempty
  refine ⟨t,Finset.mem_range.mp ht,?_⟩
  have total : S.card=∑ c∈T,w c :=
    Finset.card_eq_sum_card_fiberwise (f:=color) (fun p hp => Finset.mem_range.mpr (bounded p hp))
  calc
    _ = ∑ c∈T,w c := total
    _ ≤ ∑ _c∈T,w t := Finset.sum_le_sum maximal
    _ = m*w t := by simp [T]

noncomputable def chosenMembers (S : Finset ℕ) (R : ℕ → Prop) : Finset ℕ := by
  classical
  exact S.filter R

/-- A heightwise proper coloring yields a single infinite choice function.
At each height it retains a heaviest class of the given finite cohort. -/
theorem select_color_classes {F : Coordinates} {P : ℕ → Prop}
    (pos : ∀ j, 0<F.q j) (valid : ∀ p, P p → F.valid p)
    (cohort : ℕ → Finset ℕ) (eligible : ∀ k, ∀ p∈cohort k, P p)
    (correctHeight : ∀ k, ∀ p∈cohort k, F.height p=k)
    (color : ℕ → ℕ) (palette : ℕ → ℕ) (palettePos : ∀ k, 0<palette k)
    (bounded : ∀ k, ∀ p∈cohort k, color p<palette k)
    (proper : ∀ a c, Edge F P a c → color a≠color c) :
    ∃ R : ℕ → Prop,
      (∀ p, R p → P p) ∧
      (∀ k, (cohort k).card ≤ palette k*(chosenMembers (cohort k) R).card) ∧
      (∀ a b c d, R a → R b → R c → R d → F.word a+F.word b=F.word c+F.word d →
        (F.word a=F.word c ∧ F.word b=F.word d) ∨ (F.word a=F.word d ∧ F.word b=F.word c)) := by
  classical
  choose selected before count using fun k => heavy_class (cohort k) color (palette k) (palettePos k) (bounded k)
  let R (p : ℕ) : Prop := p∈cohort (F.height p) ∧ color p=selected (F.height p)
  have sub (p : ℕ) (hp : R p) : P p := eligible _ _ hp.1
  have ind (a c : ℕ) (ha : R a) (hc : R c) : ¬Edge F P a c := by
    intro edge
    apply proper _ _ edge
    rw [ha.2,hc.2,edge_same_height pos valid edge]
  refine ⟨R,sub,?_,fun _ _ _ _ ha hb hc hd eq => independent_sidon sub ind ha hb hc hd eq⟩
  intro k
  have same : (chosenMembers (cohort k) R) =
      (cohort k).filter (fun p => color p=selected k) := by
    ext p
    simp only [chosenMembers,Finset.mem_filter]
    by_cases hp : p∈cohort k
    · have h := correctHeight k p hp
      simp [hp,R,h]
    · simp [hp]
  rw [same]
  exact count k

end DenseSidon.MixedRadix.PrimeReconstruction
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.heavy_class
#print axioms DenseSidon.MixedRadix.PrimeReconstruction.select_color_classes
