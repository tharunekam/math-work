import GraphCut
import Mathlib

/-! Finset neighborhood expansion in the original Mathlib simple graph. -/
namespace Ramsey552.GraphExpansion
open SimpleGraph Finset Ramsey552.CutIncidence

variable {V : Type*}

private noncomputable def enumeration (s : Finset V) : Fin s.card ≃ ↥s :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm

private noncomputable def elem (s : Finset V) (fallback : V) (i : Nat) : V :=
  if h : i < s.card then ((enumeration s ⟨i,h⟩ : s) : V) else fallback

private theorem elem_mem (s : Finset V) (fallback : V) {i : Nat} (h : i < s.card) :
    elem s fallback i ∈ s := by simp [elem,h]

private theorem elem_inj (s : Finset V) (fallback : V) (i j : Nat)
    (hij : i < j) (hj : j < s.card) : elem s fallback i ≠ elem s fallback j := by
  intro h
  have hi : i < s.card := by omega
  simp only [elem, dif_pos hi, dif_pos hj] at h
  have eq := (enumeration s).injective (Subtype.ext h)
  exact (Nat.ne_of_lt hij) (congrArg Fin.val eq)

private theorem total_eq_sum (n : Nat) (f : Nat → Int) :
    total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp [total, Finset.sum_range_succ, ih]

private theorem total_enum (s : Finset V) (fallback : V) (f : V → Int) :
    total s.card (fun i => f (elem s fallback i)) = ∑ v ∈ s, f v := by
  rw [total_eq_sum, ← Fin.sum_univ_eq_sum_range]
  calc
    (∑ i : Fin s.card, f (elem s fallback i)) =
        ∑ i : Fin s.card, f ((enumeration s i : s) : V) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [elem,i.isLt]
    _ = ∑ v : s, f v := (enumeration s).sum_comp (fun v : s => f v)
    _ = ∑ v ∈ s, f v := by rw [Finset.univ_eq_attach, Finset.sum_attach s f]

/-- Cut-incidence second moment for arbitrary finite subsets of the carrier:
the scalar e counts, for each y in Y, the neighbors of y in X. -/
theorem finset_cut_square (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (X Y : Finset V) :
    let e : Int := ∑ y ∈ Y, ((X.filter (fun x => G.Adj x y)).card : Int)
    e*e ≤ (Y.card:Int)*(e + (X.card:Int)*((X.card:Int)-1)) := by
  classical
  by_cases zero : X = ∅
  · simp [zero]
  obtain ⟨v₀,_⟩ := Finset.nonempty_iff_ne_empty.mpr zero
  let rows := elem X v₀
  let cols := elem Y v₀
  let B := fun i u => decide (G.Adj (rows i) (cols u))
  have one (y : V) : total X.card (fun i => bit (decide (G.Adj (rows i) y))) =
      ((X.filter (fun x => G.Adj x y)).card : Int) := by
    change total X.card (fun i => (fun x => bit (decide (G.Adj x y))) (elem X v₀ i)) = _
    calc
      _ = ∑ x ∈ X, bit (decide (G.Adj x y)) :=
        total_enum X v₀ (fun x => bit (decide (G.Adj x y)))
      _ = ∑ x ∈ X, (if G.Adj x y then (1:Int) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases ha : G.Adj x y <;> simp [bit,ha]
      _ = _ := Finset.sum_boole _ _
  have all : total Y.card (col X.card B) =
      ∑ y ∈ Y, ((X.filter (fun x => G.Adj x y)).card : Int) :=
    (congrArg (total Y.card) (funext fun u => one (cols u))).trans
      (total_enum Y v₀ (fun y => ((X.filter (fun x => G.Adj x y)).card : Int)))
  have result := GraphCut.cut_square G free X.card Y.card rows cols
    (elem_inj X v₀) (elem_inj Y v₀)
  change total Y.card (col X.card B) * total Y.card (col X.card B) ≤
    (Y.card:Int)*(total Y.card (col X.card B) + (X.card:Int)*((X.card:Int)-1)) at result
  rwa [all] at result

/-- If Y contains all neighbors of X and every vertex of X has degree at least
d, the two-path incidence bound holds for the cardinalities of X and Y.
No disjointness assumption is needed. -/
theorem cover_bound [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (X Y : Finset V) (d : Nat)
    (lower : ∀ v ∈ X, d ≤ G.degree v)
    (cover : ∀ v ∈ X, ∀ y, G.Adj v y → y ∈ Y) :
    d*d*X.card ≤ Y.card*(d+X.card) := by
  classical
  by_cases zero : X = ∅
  · simp [zero]
  obtain ⟨v₀,h₀⟩ := Finset.nonempty_iff_ne_empty.mpr zero
  let rows := elem X v₀
  let cols := elem Y v₀
  have hrow : ∀ i < X.card,
      (d : Int) ≤ total Y.card (fun u => bit (decide (G.Adj (rows i) (cols u)))) := by
    intro i hi
    have hmem : rows i ∈ X := elem_mem X v₀ hi
    have heq : Y.filter (fun y => G.Adj (rows i) y) = G.neighborFinset (rows i) := by
      ext y
      rw [Finset.mem_filter, G.mem_neighborFinset]
      exact ⟨And.right, fun h => ⟨cover _ hmem _ h,h⟩⟩
    change (d : Int) ≤ total Y.card (fun u => (fun y => bit (decide (G.Adj (rows i) y))) (elem Y v₀ u))
    have count : (∑ y ∈ Y, bit (decide (G.Adj (rows i) y))) = (G.degree (rows i) : Int) := by
      calc
        _ = ∑ y ∈ Y, (if G.Adj (rows i) y then (1:Int) else 0) := by
              apply Finset.sum_congr rfl
              intro y _
              by_cases ha : G.Adj (rows i) y <;> simp [bit,ha]
        _ = _ := by rw [Finset.sum_boole, heq, G.card_neighborFinset_eq_degree]
    calc
      (d : Int) ≤ (G.degree (rows i) : Int) := by exact_mod_cast lower _ hmem
      _ = ∑ y ∈ Y, bit (decide (G.Adj (rows i) y)) := count.symm
      _ = _ := (total_enum Y v₀ (fun y => bit (decide (G.Adj (rows i) y)))).symm
  have result := GraphCut.neighbor_expansion G free X.card Y.card (d:Int)
    (Finset.card_pos.mpr ⟨v₀,h₀⟩) (by positivity) rows cols
    (elem_inj X v₀) (elem_inj Y v₀) hrow
  have y0 : 0 ≤ (Y.card:Int) := by positivity
  have bound : (d:Int)*d*X.card ≤ (Y.card:Int)*(d+X.card) := result.trans (Int.mul_le_mul_of_nonneg_left (by omega) y0)
  exact_mod_cast bound

end Ramsey552.GraphExpansion

#print axioms Ramsey552.GraphExpansion.cover_bound

#print axioms Ramsey552.GraphExpansion.finset_cut_square
