import ReplacementEdgePolynomial
import ReplacementVacancies

/-! Finite deterministic realization of the vacancy-price contraction on
actual square-free cube graphs, and its consequence for the canonical statement. -/

open Filter Finset SimpleGraph
open scoped Classical BigOperators

namespace MathFleet.W58.VacancyPrice

open MathFleet.W58.MultilinearRounding
open MathFleet.W58.ReplacementEdgePolynomial
open MathFleet.W58.ReplacementVacancies
open MathFleet.W58.RowReplacement

private theorem price_interpolates {ι : Type*} [DecidableEq ι]
    (E V : (ι → ℝ) → ℝ) (hE : Interpolates E) (hV : Interpolates V) (price : ℝ) :
    Interpolates (fun x => E x - price * V x) := by
  intro x hx i t ht
  change E (Function.update x i t) - price * V (Function.update x i t) =
    (1-t) * (E (Function.update x i 0) - price * V (Function.update x i 0)) +
    t * (E (Function.update x i 1) - price * V (Function.update x i 1))
  rw [hE x hx i t ht, hV x hx i t ht]
  ring

/-- For any real price, some actual subset of the retained directions
achieves at least the price at the fractional constant selector. -/
theorem replacementBound (price : ℝ) : ReplacementBound price := by
  intro n hn G hG hf t ht ht1
  let F := fun x : Fin n → ℝ => edgePart G x - price * vacancyPart G x
  have hF : Interpolates F :=
    price_interpolates _ _ (edgePart_interpolates G) (vacancyPart_interpolates G) price
  obtain ⟨S, hs⟩ := exists_subset_ge_constant F hF t ⟨ht, ht1⟩
  refine ⟨graph G S, graph_le G S, graph_free G S hf, ?_⟩
  change edgePart G (fun _ => t) - price * vacancyPart G (fun _ => t) ≤
    edgePart G (fun i => if i ∈ S then 1 else 0) -
      price * vacancyPart G (fun i => if i ∈ S then 1 else 0) at hs
  rw [edgePart_constant hn G hG t, vacancyPart_constant G t,
      edgePart_binary hn G S, vacancyPart_binary G S] at hs
  simpa only [mul_assoc] using hs

/-- The remaining analytic condition at a single fixed nonnegative price is
equivalent to the original Lean theorem. -/
theorem root_iff_cap (price : ℝ) (hprice : 0 ≤ price) :
    (type_of% @Erdos86.erdos_86) ↔ Cap price :=
  root_iff_cap_of_replacement price hprice (replacementBound price)

end MathFleet.W58.VacancyPrice

#print axioms MathFleet.W58.VacancyPrice.replacementBound
#print axioms MathFleet.W58.VacancyPrice.root_iff_cap
