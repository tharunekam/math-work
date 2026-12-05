import RowReplacement
import VacancyPrice
import MultilinearRounding

/-! The expected vacancy under independent choices of which original rows
to retain, expressed as a square-free polynomial in the row selectors. -/

open Finset SimpleGraph
open scoped BigOperators Classical
open OMA.R_Erdos86_erdos_86_R2
open MathFleet.W58.AlternatingLayers
open MathFleet.W58.RowReplacement
open MathFleet.W58.MultilinearRounding

namespace MathFleet.W58.ReplacementVacancies

variable {n : ℕ}

noncomputable def emptyFlags (G : SimpleGraph (Cube n)) :
    Finset (Cube n × (Fin n × Fin n)) :=
  ((univ ×ˢ directions n).filter fun q => flag G q.1 q.2.1 q.2.2 false false)

private theorem distinct_axes (G : SimpleGraph (Cube n))
    {q : Cube n × (Fin n × Fin n)} (hq : q ∈ emptyFlags G) : q.2.1 ≠ q.2.2 :=
  (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2).2

theorem card_emptyFlags (G : SimpleGraph (Cube n)) :
    (emptyFlags G).card = EmptySquare.emptyCount G := by
  classical
  unfold emptyFlags EmptySquare.emptyCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  rintro ⟨v, i, j⟩ hm
  have hij : i ≠ j := (Finset.mem_filter.mp (Finset.mem_product.mp hm).2).2
  have hc : flip (flip v i) j = flip (flip v j) i := flip_comm v hij
  change flag G v i j false false ↔
    (¬ G.Adj v (flip v i) ∧ ¬ G.Adj (flip v j) (flip (flip v i) j) ∧
     ¬ G.Adj v (flip v j) ∧ ¬ G.Adj (flip v i) (flip (flip v i) j))
  simp [flag, parallel, ← hc, and_assoc]

noncomputable def selector (G : SimpleGraph (Cube n)) (x : Fin n → ℝ) : ℝ :=
  ∑ q ∈ emptyFlags G, ∏ i ∈ ({q.2.1, q.2.2} : Finset (Fin n)), x i

private theorem selector_pair (G : SimpleGraph (Cube n)) (x : Fin n → ℝ) :
    selector G x = ∑ q ∈ emptyFlags G, x q.2.1 * x q.2.2 := by
  apply Finset.sum_congr rfl
  intro q hq
  simp [distinct_axes G hq]

theorem selector_constant (G : SimpleGraph (Cube n)) (t : ℝ) :
    selector G (fun _ => t) = t^2 * (EmptySquare.emptyCount G : ℝ) := by
  rw [selector_pair]
  simp [card_emptyFlags, pow_two, nsmul_eq_mul, mul_comm]

theorem selector_binary (G : SimpleGraph (Cube n)) (S : Finset (Fin n)) :
    selector G (fun i => if i ∈ S then 1 else 0) =
      (EmptySquare.emptyCount (graph G S) : ℝ) := by
  classical
  let keep (q : Cube n × (Fin n × Fin n)) : Prop := q.2.1 ∈ S ∧ q.2.2 ∈ S
  have retained : ((emptyFlags G).filter keep).card = EmptySquare.emptyCount (graph G S) := by
    rw [emptyCount_graph]
    apply congrArg Finset.card
    ext q
    simp only [emptyFlags, Finset.mem_filter, keep]
    tauto
  rw [selector_pair, ← retained]
  calc
    _ = ∑ q ∈ emptyFlags G, (if keep q then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases hi : q.2.1 ∈ S <;> by_cases hj : q.2.2 ∈ S <;> simp [keep, hi, hj]
    _ = ∑ _q ∈ (emptyFlags G).filter keep, (1 : ℝ) := by rw [Finset.sum_filter]
    _ = _ := by simp

noncomputable def vacancyPart (G : SimpleGraph (Cube n)) (x : Fin n → ℝ) : ℝ :=
  selector G x / ((2 : ℝ)^n * ((n : ℝ) * n))

theorem vacancyPart_constant (G : SimpleGraph (Cube n)) (t : ℝ) :
    vacancyPart G (fun _ => t) = t^2 * VacancyPrice.vacancy G := by
  unfold vacancyPart VacancyPrice.vacancy
  rw [selector_constant]
  ring

theorem vacancyPart_binary (G : SimpleGraph (Cube n)) (S : Finset (Fin n)) :
    vacancyPart G (fun i => if i ∈ S then 1 else 0) = VacancyPrice.vacancy (graph G S) := by
  unfold vacancyPart VacancyPrice.vacancy
  rw [selector_binary]

theorem vacancyPart_interpolates (G : SimpleGraph (Cube n)) : Interpolates (vacancyPart G) := by
  have hs : Interpolates (selector G) := by
    intro x hx i t ht
    have h := weighted_sum_interpolates (emptyFlags G) (fun _ => (1 : ℝ))
      (fun q => ({q.2.1, q.2.2} : Finset (Fin n)))
    simpa only [selector, one_mul] using h x hx i t ht
  intro x hx i t ht
  unfold vacancyPart
  rw [hs x hx i t ht]
  ring

#print axioms card_emptyFlags
#print axioms vacancyPart_constant
#print axioms vacancyPart_binary
#print axioms vacancyPart_interpolates

end MathFleet.W58.ReplacementVacancies
