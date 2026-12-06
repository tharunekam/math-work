import FourBallSelectors
import Transport
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace VegaFourBall

def adj (i j : V) : Prop := Vega13Colors.edge13 i j = true
instance : DecidableRel adj := fun _ _ => inferInstanceAs (Decidable (_ = true))
abbrev Atom := V × V
noncomputable def capReal (a : Atom) (k : V) : ℝ := (generator a.1 a.2 k : ℝ)/26
noncomputable def rowReal (r : R) (a : Atom) (k : V) : ℝ := (allocation a.1 a.2 r k : ℝ)/26

private theorem sigma_filter {α : Type} (xs : List α) (p : α → Bool) (f : α → Int) :
    sigma (xs.filter p) f = sigma xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [sigma, h] at ih ⊢ <;> omega

private theorem sigma_flat {α β : Type} (xs : List α) (ys : α → List β) (f : β → Int) :
    sigma (xs.flatMap ys) f = sigma xs (fun i => sigma (ys i) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [sigma,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] using congrArg (fun z => sigma (ys x) f + z) ih

private theorem sigma_map {α β : Type} (xs : List α) (g : α → β) (f : β → Int) :
    sigma (xs.map g) f = sigma xs (fun i => f (g i)) := by
  simp only [sigma, List.map_map, Function.comp_def]

private theorem int_ite_ext (p : Prop) (d e : Decidable p) (a b : Int) :
    @ite Int p d a b = @ite Int p e a b := by
  have equal : d = e := Subsingleton.elim d e
  cases equal
  rfl

theorem ordered_edge_sum (x y : V → Int) :
    sigma edges (fun e => x e.1 * y e.2) =
      ∑ i : V, ∑ j : V, if adj i j then x i * y j else 0 := by
  calc
    _ = sigma (List.finRange 13) (fun i => sigma (List.finRange 13)
        (fun j => if Vega13Colors.edge13 i j then x i * y j else 0)) := by
      rw [exact_edges, sigma_filter, sigma_flat]
      apply congrArg (sigma (List.finRange 13))
      funext i
      exact sigma_map (List.finRange 13) (fun j => (i,j)) _
    _ = _ := by
      simp only [Fin.sum_univ_def, sigma, adj]
      apply congrArg (fun g : V → Int => ((List.finRange 13).map g).sum)
      funext i
      apply congrArg (fun g : V → Int => ((List.finRange 13).map g).sum)
      funext j
      first
      | rfl
      | exact int_ite_ext _ _ _ _ _
      | congr 1 <;> first | rfl | apply Subsingleton.elim
      | by_cases h : Vega13Colors.edge13 i j = true
        · exact (if_pos h).trans (if_pos h).symm
        · exact (if_neg h).trans (if_neg h).symm
      | fin_cases i <;> fin_cases j <;> rfl

private theorem total_fin (x y : Profile) : total x y =
    ∑ r : R, ∑ i : V, ∑ j : V, if adj i j then x r i * y r j else 0 := by
  unfold total
  calc
    _ = sigma (List.finRange 4) (fun r =>
        ∑ i : V, ∑ j : V, if adj i j then x r i * y r j else 0) := by
      apply congrArg (sigma (List.finRange 4))
      funext r
      exact ordered_edge_sum (x r) (y r)
    _ = _ := by simp only [Fin.sum_univ_def, sigma]

theorem row_feasible (r : R) (a : Atom) (i : V) :
    0 ≤ rowReal r a i ∧ rowReal r a i ≤ capReal a i := by
  have h := allocation_fits a.1 a.2 r i
  have h0 : (0:ℝ) ≤ (allocation a.1 a.2 r i : ℝ) := by exact_mod_cast h.1
  have h1 : (allocation a.1 a.2 r i : ℝ) ≤ (generator a.1 a.2 i : ℝ) := by exact_mod_cast h.2
  unfold rowReal capReal
  constructor <;> linarith

theorem row_mass (r : R) (a : Atom) : ∑ i : V, rowReal r a i = 1/2 := by
  have m : ∑ i : V, allocation a.1 a.2 r i = 13 := by
    rw [Fin.sum_univ_def]
    exact allocation_mass a.1 a.2 r
  have mr : ∑ i : V, (allocation a.1 a.2 r i : ℝ) = 13 := by exact_mod_cast m
  simp only [rowReal, ← Finset.sum_div, mr]
  norm_num

theorem real_mixed_bound (a b : Atom) :
    (∑ r : R, VegaTransport.form adj (rowReal r a) (rowReal r b)) ≤ 104/676 := by
  have h := original_mixed_bound a.1 a.2 b.1 b.2
  rw [total_fin] at h
  have hh : (∑ r : R, ∑ i : V, ∑ j : V, if adj i j then
      (allocation a.1 a.2 r i : ℝ) * (allocation b.1 b.2 r j : ℝ) else 0) ≤ 104 := by
    exact_mod_cast h
  unfold VegaTransport.form rowReal
  have term (r : R) (i j : V) :
      (if adj i j then ((allocation a.1 a.2 r i : ℝ)/26)*((allocation b.1 b.2 r j : ℝ)/26) else 0) =
      (if adj i j then (allocation a.1 a.2 r i : ℝ)*(allocation b.1 b.2 r j : ℝ) else 0)/676 := by
    by_cases e : adj i j <;> simp only [e,if_true,if_false] <;> ring
  simp_rw [term, ← Finset.sum_div]
  linarith

end VegaFourBall
#print axioms VegaFourBall.row_feasible
#print axioms VegaFourBall.row_mass
#print axioms VegaFourBall.real_mixed_bound
