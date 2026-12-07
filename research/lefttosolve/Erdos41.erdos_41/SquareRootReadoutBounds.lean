module
prelude
public import FilteredSidonLedger
public import Init.Grind
public import Init.Grind.Ordered.Int
public import Init.GrindInstances.Ring.Int

@[expose] public section
namespace Erdos41.SquareRootReadoutBounds
open IntegerHistogram FilteredSidonLedger

/-- Codegrees supply the proper-pair budget; Cauchy proves the exact
combinatorial exponent in the converse, without taking real roots. -/
theorem edge_bound (deg : List Int) (n g : Int) (n0 : 0≤n) (g0 : 0≤g)
    (slots : count deg=n) (simple : mass deg≤n^2)
    (codeg : energy deg-mass deg ≤ g*n*(n-1)) :
    (mass deg)^2 ≤ (g+1)*n^3 := by
  have cs : (mass deg)^2 ≤ count deg*energy deg := finite_cauchy id deg
  rw [slots] at cs
  have en : energy deg ≤ n^2+g*n*(n-1) := by omega
  have mul := Int.mul_le_mul_of_nonneg_left en n0
  have gn : 0≤g*n*n := Int.mul_nonneg (Int.mul_nonneg g0 n0) n0
  have eq : n*(n^2+g*n*(n-1))=(g+1)*n^3-g*n*n := by grind
  omega

/-- Any all-scale square-root witness gives an all-scale cubic bound for
the original site count. Constants need not be optimized. -/
theorem return_to_sites {X C e g n : Nat} (sq : X ≤ C*e^2)
    (bound : e^2 ≤ (g+1)*n^3) : X ≤ (C*(g+1))*n^3 := by
  rw [Nat.mul_assoc]
  exact Nat.le_trans sq (Nat.mul_le_mul_left _ bound)

/-- A native-shift capacity of one on integer labels implies a common-tail
capacity of one on any graph representing selected pair sums. -/
theorem sum_codegree (U : Nat → Prop) {p q a b : Nat}
    (unique : ∀ x y z w, U x → U y → U z → U w →
      x+q=y+p → z+q=w+p → x=z)
    (pa : U (p+a)) (qa : U (q+a)) (pb : U (p+b)) (qb : U (q+b)) : a=b := by
  have h := unique _ _ _ _ pa qa pb qb (by omega) (by omega)
  omega

/-- The analogous statement retains the positive orientation for the two
edges at each common tail. -/
theorem gap_codegree (V : Nat → Prop) {p q a b : Nat}
    (unique : ∀ x y z w, V x → V y → V z → V w →
      x+q=y+p → z+q=w+p → x=z)
    (a1 : a<p) (a2 : a<q) (b1 : b<p) (b2 : b<q)
    (pa : V (p-a)) (qa : V (q-a)) (pb : V (p-b)) (qb : V (q-b)) : a=b := by
  have h := unique _ _ _ _ pa qa pb qb (by omega) (by omega)
  omega

end Erdos41.SquareRootReadoutBounds
