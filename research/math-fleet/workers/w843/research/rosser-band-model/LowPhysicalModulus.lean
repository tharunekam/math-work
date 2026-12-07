import LowPartition
import LowShellBudget
import BlockSingleExtra

namespace Fleet687.Rosser.HornerBound

open Finset Nat Fleet687.Bonferroni

/-- The completely exact terminal wheel is bounded independently of x. -/
def wheelK : ℕ := 2*(2^786432)^(2*(2^786432+1))
def lowCap (c m : ℕ) : ℕ :=
  2*edge c m 0*∏ j∈range (m+1),(edge c m j)^(2*halfOrder c m j)

private theorem weighted_orders (m : ℕ) :
    (∑ j∈range m,lowRank j*2^(m-j))=2*binaryCharge m := by
  induction m with
  | zero => simp [binaryCharge]
  | succ m ih =>
    have double : (∑ j∈range m,lowRank j*2^(m+1-j)) =
        2*(∑ j∈range m,lowRank j*2^(m-j)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have h := mem_range.mp hj
      rw [show m+1-j=m-j+1 by omega,pow_succ]
      ring
    rw [sum_range_succ,double,ih,show m+1-m=1 by omega,pow_one,binaryCharge]
    ring

theorem physical_low_moduli (x c m : ℕ) (base : 0<c) :
    ∀ T∈(state x c m).core∪(state x c m).extra,(∏ p∈T,p)≤lowCap c m := by
  let Q := block x c m
  let k := halfOrder c m
  let cap := edge c m
  let A := ∏ j∈range (m+1),(cap j)^(2*k j)
  have caps (j : ℕ) (_hj : j<m+1) : 1≤cap j ∧ cap j≤cap 0 :=
    ⟨by dsimp [cap,edge]; positivity,edge_antitone c m (Nat.zero_le _)⟩
  have size (j : ℕ) (hj : j<m+1) (p : ℕ) (member : p∈Q j) : p≤cap j := by
    change p∈bandPrimes (lowLimit x c m) (edge c m) m j at member
    by_cases early : j<m
    · rw [bandPrimes,if_pos early] at member
      exact (mem_filter.mp member).2.2
    · have eq : j=m := by omega
      subst j
      rw [bandPrimes,if_neg (Nat.lt_irrefl _)] at member
      exact (mem_filter.mp member).2.2
  have both := accumulated_one_extra 2 (cap 0) Q k cap (m+1) (by decide) caps size
    (physical_blocks_disjoint base x m)
  intro T hT
  have h : (∏ p∈T,p)≤(2*A)*cap 0 := by
    rcases mem_union.mp hT with core|extra
    · exact (both.1 T core).trans (by simpa using Nat.mul_le_mul_left (2*A) (caps 0 (by omega)).1)
    · exact both.2 T extra
  simpa only [A,cap,k,lowCap,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h

theorem lowCap_level (c m : ℕ) (small : c≤2048) :
    lowCap c m ≤ wheelK*2^(31*(128*c*2^m)) := by
  let U (j : ℕ) := (edge c m j)^(2*halfOrder c m j)
  have replace (j : ℕ) (hj : j∈range m) :
      U j=2^((384*c)*(lowRank j*2^(m-j))) := by
    have h := mem_range.mp hj
    dsimp [U,edge,halfOrder,lowRank]
    rw [if_pos h,←pow_mul]
    congr 1
    ring
  have main : (∏ j∈range m,U j)=2^((384*c)*(2*binaryCharge m)) := by
    calc _ = ∏ j∈range m,(2:ℕ)^((384*c)*(lowRank j*2^(m-j))) := prod_congr rfl replace
         _ = _ := by rw [prod_pow_eq_pow_sum,←mul_sum,weighted_orders]
  have cap : 2^(384*c)≤(2:ℕ)^786432 := Nat.pow_le_pow_right (by decide) (by omega)
  have last : U m≤(2^786432)^(2*(2^786432+1)) := by
    dsimp only [U,halfOrder]
    rw [edge_last,if_neg (Nat.lt_irrefl _)]
    exact (Nat.pow_le_pow_left cap _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have exp : 3*(128*c*2^m)+(384*c)*(2*binaryCharge m) ≤ 31*(128*c*2^m) := by
    have h := Nat.mul_le_mul_left (128*c) (charge_with_correction m)
    nlinarith only [h]
  have level := Nat.pow_le_pow_right (by decide : 0<2) exp
  change 2*edge c m 0*(∏ j∈range (m+1),U j)≤_
  rw [prod_range_succ,main,edge_top]
  calc
    _ = 2*(2^(3*(128*c*2^m))*2^((384*c)*(2*binaryCharge m)))*U m := by ring
    _ ≤ 2*2^(31*(128*c*2^m))*((2^786432)^(2*(2^786432+1))) := by
      rw [←pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 level) last
    _ = _ := by unfold wheelK; ring

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.physical_low_moduli
#print axioms Fleet687.Rosser.HornerBound.lowCap_level
