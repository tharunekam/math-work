import ReplacementEdgePolynomial
import ReplacementVacancies

/-! Arbitrary marked retention on the actual canonical cube graph. The
midpoint second difference is the finite covariance budget for vacancy. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2
open MathFleet.W58.AlternatingLayers MathFleet.W58.RowReplacement
open MathFleet.W58.VacancyPrice MathFleet.W58.MultilinearRounding
open MathFleet.W58.ReplacementEdgePolynomial MathFleet.W58.ReplacementVacancies

namespace MathFleet.W58.MarkedReplacement

variable {n : ℕ}

/-- Every fractional selector is dominated by an actual retained-axis subset. -/
theorem replacement_ge_selector (hn : 2 ≤ n) (G : SimpleGraph (Cube n))
    (price : ℝ) (x : Fin n → ℝ) (hx : InUnitCube x) :
    ∃ S : Finset (Fin n),
      edgePart G x - price * vacancyPart G x ≤
        excess (graph G S) - price * vacancy (graph G S) := by
  let F := fun y : Fin n → ℝ => edgePart G y - price * vacancyPart G y
  have hF : Interpolates F := by
    intro y hy i t ht
    change edgePart G (Function.update y i t) - price * vacancyPart G (Function.update y i t) =
      (1-t) * (edgePart G (Function.update y i 0) - price * vacancyPart G (Function.update y i 0)) +
      t * (edgePart G (Function.update y i 1) - price * vacancyPart G (Function.update y i 1))
    rw [edgePart_interpolates G y hy i t ht, vacancyPart_interpolates G y hy i t ht]
    ring
  obtain ⟨y, hy, hle⟩ := exists_binary_ge F hF x hx
  let S := (Finset.univ : Finset (Fin n)).filter fun i => y i = 1
  have hS : (fun i => if i ∈ S then (1 : ℝ) else 0) = y := by
    funext i
    rcases hy i with h | h <;> simp [S, h]
  refine ⟨S, ?_⟩
  rw [← edgePart_binary hn G S, ← vacancyPart_binary G S, hS]
  exact hle

/-- Marked half-retention selector; the mark may have either sign. -/
noncomputable def marked (a : ℝ) (b : Fin n → ℝ) : Fin n → ℝ := fun i => 1/2 + a*b i

theorem marked_in_unit (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (b : Fin n → ℝ) (hb : ∀ i, |b i| ≤ 1) : InUnitCube (marked a b) := by
  intro i
  have hi := abs_le.mp (hb i)
  have hl := mul_le_mul_of_nonneg_left hi.1 ha
  have hu := mul_le_mul_of_nonneg_left hi.2 ha
  change 0 ≤ 1/2 + a*b i ∧ 1/2 + a*b i ≤ 1
  constructor <;> linarith only [hl, hu, ha']

theorem marked_neg_in_unit (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (b : Fin n → ℝ) (hb : ∀ i, |b i| ≤ 1) : InUnitCube (marked (-a) b) := by
  have h := marked_in_unit a ha ha' (fun i => -b i) (fun i => by simpa only [abs_neg] using hb i)
  have he : marked (-a) b = marked a (fun i => -b i) := by
    funext i
    unfold marked
    ring
  rw [he]
  exact h

theorem edge_midpoint (G : SimpleGraph (Cube n)) (a : ℝ) (b : Fin n → ℝ) :
    edgePart G (marked a b) + edgePart G (marked (-a) b) =
      2 * edgePart G (fun _ => 1/2) := by
  unfold edgePart marked
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem selector_as_pair (G : SimpleGraph (Cube n)) (x : Fin n → ℝ) :
    selector G x = ∑ q ∈ emptyFlags G, x q.2.1 * x q.2.2 := by
  unfold selector
  apply Finset.sum_congr rfl
  intro q hq
  have hij : q.2.1 ≠ q.2.2 :=
    (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2).2
  simp [hij]

theorem vacancy_midpoint (G : SimpleGraph (Cube n)) (a : ℝ) (b : Fin n → ℝ) :
    vacancyPart G (marked a b) + vacancyPart G (marked (-a) b) =
      2 * vacancyPart G (fun _ => 1/2) + 2*a^2*vacancyPart G b := by
  have hs : selector G (marked a b) + selector G (marked (-a) b) =
      2 * selector G (fun _ => 1/2) + 2*a^2*selector G b := by
    simp only [selector_as_pair, marked]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q _
    ring
  unfold vacancyPart
  rw [← add_div, hs]
  ring

/-- If every actual deterministic replacement obeys a price cap, the
marked quadratic vacancy contribution cannot be too negative. This is
a genuine canonical-graph inequality, in the rooted normalization. -/
theorem marked_covariance_budget (hn : 2 ≤ n) (G : SimpleGraph (Cube n))
    (price B a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (b : Fin n → ℝ) (hb : ∀ i, |b i| ≤ 1)
    (cap : ∀ S : Finset (Fin n),
      excess (graph G S) - price * vacancy (graph G S) ≤ B) :
    -(B - (edgePart G (fun _ => 1/2) - price * vacancyPart G (fun _ => 1/2))) ≤
      price*a^2*vacancyPart G b := by
  obtain ⟨S, hs⟩ := replacement_ge_selector hn G price (marked a b) (marked_in_unit a ha ha' b hb)
  obtain ⟨T, ht⟩ := replacement_ge_selector hn G price (marked (-a) b)
    (marked_neg_in_unit a ha ha' b hb)
  have hp := hs.trans (cap S)
  have hm := ht.trans (cap T)
  have he := edge_midpoint G a b
  have hv := congrArg (fun z : ℝ => price*z) (vacancy_midpoint G a b)
  nlinarith only [hp, hm, he, hv]

#print axioms replacement_ge_selector
#print axioms marked_in_unit
#print axioms marked_neg_in_unit
#print axioms edge_midpoint
#print axioms vacancy_midpoint
#print axioms marked_covariance_budget

end MathFleet.W58.MarkedReplacement
