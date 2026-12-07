import RamseyShortfallQuantiles
import RamseyCriticalShortfall
import RamseyQuantileThreshold

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A color-fixed filter containing all vertices whose mixed deficit is
at most the indicated allowance. -/
def lowRows (G : SimpleGraph V) [DecidableRel G.Adj] (D K : ℕ) : Finset V :=
  Finset.univ.filter (fun u => rowShortfall G D u≤K)

theorem low_rows_fraction (G : SimpleGraph V) [DecidableRel G.Adj] (D k J : ℕ)
    (order : 301≤Fintype.card V) (first : 2^((k-2)/2)≤Fintype.card V)
    (high : 8*D<Fintype.card V-1) (cap : ∀ u v,mixedCount G u v≤D)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1))
    (certificate : Erdos77Quantiles.good (4*(J*J)) k) :
    J*(lowRows G D (Fintype.card V-D)).card<Fintype.card V ∨
      J*(lowRows Gᶜ D (Fintype.card V-D)).card<Fintype.card V := by
  classical
  let n := Fintype.card V
  let z := n.sqrt
  let L := z+2
  have dd : D≤n := by change 8*D<n-1 at high; omega
  have dk : D+(n-D)=n := by omega
  have below : z*z≤n := by
    have h : z*z<n+1 := Nat.sqrt_mul_sqrt_lt_succ n
    omega
  have upper : n+1≤(z+1)*(z+1) := Nat.succ_le_succ_sqrt n
  have radius : D+(n-D)≤L*(L-1) := by
    rw [dk]
    change n≤(z+2)*((z+2)-1)
    rw [show z+2-1=z+1 by omega]
    exact (Nat.le_trans (by omega : n≤(z+1)*(z+1))
      (Nat.mul_le_mul_right _ (by omega : z+1≤z+2)))
  have quad := Erdos77Saturated.rounding_square n z (by change 301≤n at order; omega) below
  have np : 0<n := by change 301≤n at order; omega
  have bound := low_shortfall_rows_or_columns G D k order high cap red blue
  rcases bound with r | b
  · left
    exact Erdos77Quantiles.cardinal_fraction k n L _ J np first quad
      (r (n-D) L (by dsimp [L]; omega) radius) certificate
  · right
    exact Erdos77Quantiles.cardinal_fraction k n L _ J np first quad
      (b (n-D) L (by dsimp [L]; omega) radius) certificate

/-- In a critical graph at an eightfold Ramsey jump, strictly fewer
than one J-th of the vertices may have deficit at most N-D in the
selected orientation. -/
theorem critical_low_rows_fraction (k J : ℕ) (large : 724≤k)
    (G : SimpleGraph (Fin (diagonalRamsey (k+1)-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1))
    (high : 8*(diagonalRamsey k-1)<diagonalRamsey (k+1)-2)
    (certificate : Erdos77Quantiles.good (4*(J*J)) k) :
    let n := diagonalRamsey (k+1)-1
    let D := diagonalRamsey k-1
    J*(lowRows G D (n-D)).card<n ∨ J*(lowRows Gᶜ D (n-D)).card<n := by
  classical
  have first := Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-2)/2) (k+1) (by omega) (by omega)
  have upper : 512≤2^((k-2)/2) := by
    calc
      512 = 2^9 := by decide
      _ ≤ 2^((k-2)/2) := Nat.pow_le_pow_right (by decide) (by omega)
  have card : Fintype.card (Fin (diagonalRamsey (k+1)-1))=diagonalRamsey (k+1)-1 := Fintype.card_fin _
  have enough : 301≤Fintype.card (Fin (diagonalRamsey (k+1)-1)) := by rw [card]; omega
  have first' : 2^((k-2)/2)≤Fintype.card (Fin (diagonalRamsey (k+1)-1)) := by rw [card]; omega
  have jump : 8*(diagonalRamsey k-1)<Fintype.card (Fin (diagonalRamsey (k+1)-1))-1 := by rw [card]; omega
  simpa only [Fintype.card_fin] using low_rows_fraction G (diagonalRamsey k-1) k J enough first' jump
    (opposite_ramsey_cap G k red blue) red blue certificate

theorem critical_low_rows_half (k : ℕ) (large : 798≤k)
    (G : SimpleGraph (Fin (diagonalRamsey (k+1)-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1))
    (high : 8*(diagonalRamsey k-1)<diagonalRamsey (k+1)-2) :
    let n := diagonalRamsey (k+1)-1
    let D := diagonalRamsey k-1
    2*(lowRows G D (n-D)).card<n ∨ 2*(lowRows Gᶜ D (n-D)).card<n :=
  critical_low_rows_fraction k 2 (by omega) G red blue high (Erdos77Quantiles.half_threshold k large)

theorem critical_low_rows_quarter (k : ℕ) (large : 870≤k)
    (G : SimpleGraph (Fin (diagonalRamsey (k+1)-1))) [DecidableRel G.Adj]
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1))
    (high : 8*(diagonalRamsey k-1)<diagonalRamsey (k+1)-2) :
    let n := diagonalRamsey (k+1)-1
    let D := diagonalRamsey k-1
    4*(lowRows G D (n-D)).card<n ∨ 4*(lowRows Gᶜ D (n-D)).card<n :=
  critical_low_rows_fraction k 4 (by omega) G red blue high (Erdos77Quantiles.quarter_threshold k large)

end Erdos77Overlap

#print axioms Erdos77Overlap.low_rows_fraction
#print axioms Erdos77Overlap.critical_low_rows_fraction
#print axioms Erdos77Overlap.critical_low_rows_half
#print axioms Erdos77Overlap.critical_low_rows_quarter
