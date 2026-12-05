import RamseyDegreeWindow
import RamseySqrtTransfer

namespace Erdos77Sqrt

open Erdos77DegreeWindow Erdos77Moments

/-- The uniform residual of a finite graph forces its order into the exact
closed-form interval, with the budget condition recorded alongside both endpoints. -/
theorem graph_order_interval {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B M redMax blueMax : ℕ)
    (hN : 0 < Fintype.card V)
    (hr : ∀ i j, G.Adj i j → ((commonFinset G {i,j}).card : ℤ) ≤ (A:ℤ)-1)
    (hb : ∀ i j, Gᶜ.Adj i j → ((commonFinset Gᶜ {i,j}).card : ℤ) ≤ (B:ℤ)-1)
    (hdr : ∀ i, G.degree i ≤ redMax) (hdb : ∀ i, Gᶜ.degree i ≤ blueMax)
    (hw : ∀ d e, degreePair (Fintype.card V) redMax blueMax d e →
      (M:ℤ) ≤ (3*((d:ℤ)-(e:ℤ))-((A:ℤ)-(B:ℤ)))^2) :
    M ≤ radicand A B ∧
      A+B-residualRadius A B M+1 ≤ Fintype.card V ∧
      Fintype.card V ≤ A+B+residualRadius A B M+1 :=
  order_interval_of_residual (A := A) (B := B) (M := M) hN
    (order_with_degree_window G A B M redMax blueMax hN hr hb hdr hdb hw)

end Erdos77Sqrt

#print axioms Erdos77Sqrt.graph_order_interval
