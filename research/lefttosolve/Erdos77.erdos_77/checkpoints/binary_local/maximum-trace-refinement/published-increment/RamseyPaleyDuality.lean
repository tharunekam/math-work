prelude
import RamseyPaleyBase
import Init.Omega
import Init.Data.List.Lemmas

namespace Erdos77PaleyBase

/-- Indices of old edges that witness the obstruction for this vertex. -/
def rowIndices (v : Nat) : List Nat :=
  (List.range witnesses.length).filter (fun i =>
    match witnesses[i]? with
    | some e => (witnessSet e).contains v
    | none => false)

theorem exact_rows : outside.map rowIndices =
    [[0,2],[4,6],[2,5],[1,9],[0,6,9],[1,3],[5,7],[3,4],[4,7,8],[1,3,8],[7,8],[0,2,5,6,9]] := by decide +kernel

/-- Nat-valued weights with common denominator d. -/
def CoversAt (d : Nat) (w : Nat → Nat) : Prop :=
  ∀ row : List Nat, row ∈ outside.map rowIndices → d ≤ (row.map w).sum

def objective (w : Nat → Nat) : Nat := ((List.range 10).map w).sum

/-- The nine nonzero dual rows price every old edge at most twice. -/
theorem fractional_cover_lower (d : Nat) (w : Nat → Nat) (cover : CoversAt d w) :
    9*d ≤ 2*objective w := by
  unfold CoversAt at cover
  rw [exact_rows] at cover
  have h0 := cover [0,2] (by decide +kernel)
  have h1 := cover [4,6] (by decide +kernel)
  have h2 := cover [2,5] (by decide +kernel)
  have h3 := cover [1,9] (by decide +kernel)
  have h4 := cover [0,6,9] (by decide +kernel)
  have h5 := cover [1,3] (by decide +kernel)
  have h6 := cover [5,7] (by decide +kernel)
  have h7 := cover [3,4] (by decide +kernel)
  have h10 := cover [7,8] (by decide +kernel)
  change 9*d ≤ 2*(w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + (w 7 + (w 8 + (w 9 + (0)))))))))))
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7 h10 ⊢
  omega

private def vec (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

private theorem closed_cover (d : Nat) (w : Nat → Nat)
    (h : (outside.map rowIndices).all (fun r => decide (d ≤ (r.map w).sum))=true) :
    CoversAt d w := by
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

/-- The lower bound is attained at denominator two. -/
theorem fractional_cover_attained :
    ∃ w : Nat → Nat, CoversAt 2 w ∧ objective w=9 := by
  refine ⟨vec primal2,closed_cover _ _ ?_,?_⟩ <;> decide +kernel

/-- The minimum weight of an integral cover is exactly five. -/
theorem integral_cover_minimum :
    (∀ w : Nat → Nat,CoversAt 1 w → 5≤objective w) ∧
    ∃ w : Nat → Nat,CoversAt 1 w ∧ objective w=5 := by
  constructor
  · intro w h
    have lower := fractional_cover_lower 1 w h
    omega
  · refine ⟨vec [1,1,1,0,1,0,0,1,0,0],closed_cover _ _ ?_,?_⟩ <;> decide +kernel

end Erdos77PaleyBase
#print axioms Erdos77PaleyBase.exact_rows
#print axioms Erdos77PaleyBase.fractional_cover_lower
#print axioms Erdos77PaleyBase.fractional_cover_attained
#print axioms Erdos77PaleyBase.integral_cover_minimum
