module

public import SparseDistances
import Mathlib.Tactic.Ring

public section
namespace A154258.ShiftDifference

private theorem sixth_le_pow_two (k : Nat) : (64+k)^6 ≤ 2^(64+k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    calc
      (64+(k+1))^6 ≤ 2*(64+k)^6 := by ring_nf <;> omega
      _ ≤ 2*2^(64+k) := Nat.mul_le_mul_left _ ih
      _ = 2^(64+(k+1)) := by rw [show 64+(k+1)=(64+k)+1 by omega,Nat.pow_succ,Nat.mul_comm]

private theorem pow_two_envelope (j : Nat) (hj : 64≤j) : j^6≤2^j := by
  simpa only [show 64+(j-64)=j by omega] using sixth_le_pow_two (j-64)

private theorem exists_step_of_card {L H : Nat} (hc : (badSteps L H).card<H) :
    ∃ d, 0<d ∧ d≤H ∧ d∉badSteps L H := by
  classical
  by_contra no
  have sub : (Finset.range (H+1)).erase 0 ⊆ badSteps L H := by
    intro d hd
    obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hd
    have bound := Finset.mem_range.mp inside
    by_contra outside
    exact no ⟨d,by omega,by omega,outside⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (show 0<H+1 by omega)),
    Finset.card_range] at count
  omega

/-- The number of exceptional steps is smaller than the search interval whenever
the stated dyadic interval contains all the tested multiples. -/
theorem good_step_at_scale (L j : Nat) (hj : 64≤j)
    (height : L*(226*(L+1)*j^4)<2^j) :
    ∃ d, 0<d ∧ d≤226*(L+1)*j^4 ∧ d∉badSteps L (226*(L+1)*j^4) := by
  apply exists_step_of_card
  let H := 226*(L+1)*j^4
  have a := dyadic_attained_bound j (L*H) (by omega) height
  have b := bad_steps_bound L H
  have left : 4*j+11≤5*j := by omega
  have right : 2*j+6≤3*j := by omega
  have product := Nat.mul_le_mul left right
  have square : ((4*j+11)*(2*j+6))^2 ≤ ((5*j)*(3*j))^2 :=
    Nat.pow_le_pow_left product 2
  have cap := Nat.le_trans b (Nat.mul_le_mul_left L (Nat.le_trans a square))
  have pos : 0<j^4 := Nat.pow_pos (by omega)
  have strict : L*((5*j)*(3*j))^2 < H := by
    dsimp [H]
    ring_nf <;> omega
  exact Nat.lt_of_le_of_lt cap strict

/-- An absolute explicit search interval for a step that excludes all shared
summands across different terms, simultaneously for every initial value. -/
theorem exists_universally_disjoint_step (L : Nat) :
    ∃ d, 0<d ∧ d≤226*(L+1)*(64*(L+1))^4 ∧
      ∀ {n p i j s t b u : Nat}, i<j → j≤L → Eligible s t → Eligible b u →
        p+shift s t=n+i*d → p+shift b u=n+j*d → False := by
  let j := 64*(L+1)
  have hj : 64≤j := by dsimp [j]; omega
  have small : L*(226*(L+1)*j^4)<j^6 := by
    dsimp [j]
    ring_nf <;> omega
  obtain ⟨d,hd,bd,good⟩ := good_step_at_scale L j hj
    (Nat.lt_of_lt_of_le small (pow_two_envelope j hj))
  exact ⟨d,hd,bd,fun hij hjl hs hb low high =>
    no_shared_progression hd bd good hij hjl hs hb low high⟩

/-- For L+1≤2^k and k≥136, the interval for the spacing is at most
226*(L+1)*(3*k)^4. This gives a linear bound up to a fourth power of the logarithm. -/
theorem exists_disjoint_step_dyadic (L k : Nat) (hk : 136≤k) (hL : L+1≤2^k) :
    ∃ d, 0<d ∧ d≤226*(L+1)*(3*k)^4 ∧
      ∀ {n p i j s t b u : Nat}, i<j → j≤L → Eligible s t → Eligible b u →
        p+shift s t=n+i*d → p+shift b u=n+j*d → False := by
  have hk2 : 18306<k^2 := by
    have hkpow := Nat.pow_le_pow_left hk 2
    have base : 18306<136^2 := by decide
    omega
  have kpos : 0<k^4 := Nat.pow_pos (by omega)
  have cmul := Nat.mul_lt_mul_of_pos_right hk2 kpos
  have small : 226*(3*k)^4<k^6 := calc
    226*(3*k)^4 = 18306*k^4 := by ring
    _ < k^2*k^4 := cmul
    _ = k^6 := by ring
  have coeff := Nat.lt_of_lt_of_le small (pow_two_envelope k (by omega))
  have LL : L*(L+1)≤2^k*2^k := Nat.mul_le_mul (by omega) hL
  have powpos : 0<2^k*2^k := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have bound : L*(226*(L+1)*(3*k)^4)<2^(3*k) := calc
    L*(226*(L+1)*(3*k)^4) = (L*(L+1))*(226*(3*k)^4) := by ring
    _ ≤ (2^k*2^k)*(226*(3*k)^4) := Nat.mul_le_mul_right _ LL
    _ < (2^k*2^k)*2^k := Nat.mul_lt_mul_of_pos_left coeff powpos
    _ = 2^(3*k) := by rw [←Nat.pow_add,←Nat.pow_add]; congr 1 <;> omega
  obtain ⟨d,hd,bd,good⟩ := good_step_at_scale L (3*k) (by omega) bound
  exact ⟨d,hd,bd,fun hij hjl hs hb low high =>
    no_shared_progression hd bd good hij hjl hs hb low high⟩

#print axioms good_step_at_scale
#print axioms exists_universally_disjoint_step
#print axioms exists_disjoint_step_dyadic

end A154258.ShiftDifference
