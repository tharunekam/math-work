import CircleMultipleObservers
import CircleRadiusGrowth

namespace Erdos132.CircleOutlierBudget
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

private theorem comparison_cap (t : ℕ) (positive : 0<t) :
    2*(2+comparisons t)≤6*t^2 := by
  cases t with
  | zero => omega
  | succ t =>
    have count := twice_comparisons (t+1)
    nlinarith only [count,Nat.zero_le t,Nat.zero_le (t*t)]

/-- The angular intersection inequality is explicit. The conclusion uses
the numbers of sites and canonical rare distances of the full set. -/
theorem physical_growth (B X : Finset Plane) (disjoint : Disjoint B X)
    (o : Plane) (r : ℝ) (positive : 0<r) (shell : ∀x∈B,dist x o=r)
    (nonempty : X.Nonempty) (small : 2*X.card≤B.card) (many : 3≤B.card)
    (P : Finset Plane) (inX : P⊆X) (away : ∀p∈P,p≠o) (I H : ℕ) (hH : 0<H)
    (old : ∀q∈X,q≠o → ((spokes B q) ∩ spectrum B).card≤I)
    (pair : ∀p∈P,∀q∈P,p≠q → ((spokes B p) ∩ (spokes B q)).card≤I)
    (density : (rareDistances (B∪X)).card+B.card≤H*B.card)
    (angular : I^3≤(100000:ℕ)^3*H^12*B.card^2) :
    P.card<4*H ∨ B.card≤(4800000:ℕ)^3*H^15 := by
  classical
  apply Erdos132.CircleRadiusGrowth.growth B.card P.card _ I H many hH density angular
  intro t ht htP
  obtain ⟨T,sub,size⟩ := exists_subset_card_eq htP
  have count := actual_many_observers B X disjoint o r positive shell nonempty small T
    (fun _ h => inX (sub h)) (fun p hp => away p (sub hp)) I old
    (fun p hp q hq => pair p (sub hp) q (sub hq))
  rw [size] at count
  have collisions := Nat.mul_le_mul_right I (comparison_cap t ht)
  have predecessor : B.card-1+1=B.card := by omega
  nlinarith only [count,small,collisions,predecessor]

end Erdos132.CircleOutlierBudget
#print axioms Erdos132.CircleOutlierBudget.physical_growth
