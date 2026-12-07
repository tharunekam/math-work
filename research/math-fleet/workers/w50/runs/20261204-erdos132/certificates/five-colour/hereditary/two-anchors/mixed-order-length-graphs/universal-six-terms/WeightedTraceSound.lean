import WeightedTrace
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Exact trace of a power of a primitive root, obtained by signed complete
cycles. This proof uses only the geometric-series identity and the primitive
root order, independently of the table's Ramanujan-sum construction. -/

namespace Erdos132.WeightedTrace

private theorem geometric {K : Type*} [Field K] (x : K) (q : ℕ) :
    ((List.range q).map (fun j => x^j)).sum * (x-1) = x^q-1 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_mul,ih,pow_succ]
    ring

theorem cycle_value {K : Type*} [Field K] {n : ℕ} {z : K} (hn : 0<n)
    (hz : IsPrimitiveRoot z n) (q k : ℕ) (qp : 0<q) (qd : q∣n) :
    ((cycle n q).map (fun j => z^(j*k))).sum = if q∣k then (q:K) else 0 := by
  let d := n/q
  have dp : 0<d := Nat.div_pos (Nat.le_of_dvd hn qd) qp
  have prod : d*q=n := Nat.div_mul_cancel qd
  have dn : d∣n := ⟨q,prod.symm⟩
  have div : n/d=q := by calc
    _ = (d*q)/d := congrArg (fun g => g/d) prod.symm
    _ = q := Nat.mul_div_cancel_left _ dp
  have phase : IsPrimitiveRoot (z^d) q := by simpa only [div] using hz.pow_of_dvd dp.ne' dn
  let w := (z^d)^k
  have eq (j : ℕ) : z^((n/q*j)*k) = w^j := by
    dsimp [w,d]
    rw [←pow_mul,←pow_mul]
    congr 1
    ring
  simp only [cycle,List.map_map,Function.comp_def,eq]
  by_cases hit : q∣k
  · have e : w=1 := (phase.pow_eq_one_iff_dvd _).mpr hit
    simp [hit,e]
  · have wn : w≠1 := fun e => hit ((phase.pow_eq_one_iff_dvd _).mp e)
    have wq : w^q=1 := by
      dsimp [w]
      rw [←pow_mul, Nat.mul_comm k, pow_mul,phase.pow_eq_one,one_pow]
    have t := geometric w q
    rw [wq,sub_self] at t
    simpa [hit] using (mul_eq_zero.mp t).resolve_right (sub_ne_zero.mpr wn)

/-- The finite signed-cycle formula is a sound trace table at each of the
six moduli actually used in the two comparisons. -/
theorem root_sum {K : Type*} [Field K] [CharZero K] {n : ℕ} {z : K}
    (allowed : n ∈ ([12,18,24,30,42,60] : List Nat)) (hz : IsPrimitiveRoot z n)
    (k : ℕ) : ((units n).map (fun h => z^(h*k))).sum = (trace n (k:Int) : K) := by
  have good : 0<n ∧ (positiveCycles n ++ negativeCycles n).all
      (fun q => decide (0<q ∧ q∣n)) = true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    rcases allowed with e|e|e|e|e|e <;> subst n <;> decide +kernel
  have eqc (q : ℕ) (hq : q ∈ positiveCycles n ++ negativeCycles n) :
      ((cycle n q).map (fun h => z^(h*k))).sum = if (k:Int)%(q:Int)=0 then (q:K) else 0 := by
    have facts : 0<q ∧ q∣n := by simpa using List.all_eq_true.mp good.2 q hq
    rw [cycle_value good.1 hz q k facts.1 facts.2]
    have iff : (k:Int)%(q:Int)=0 ↔ q∣k := by
      rw [← Int.dvd_iff_emod_eq_zero]
      exact_mod_cast Iff.rfl
    simp only [iff]
  let v (h : ℕ) := z^(h*k)
  let term (q : ℕ) := if (k:Int)%(q:Int)=0 then (q:Int) else 0
  have fold (qs : List ℕ) (ok : ∀ q∈qs, q∈positiveCycles n ++ negativeCycles n) :
      ((qs.flatMap (cycle n)).map v).sum = (((qs.map term).sum : Int):K) := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
        List.sum_cons,Int.cast_add]
      rw [ih (fun m hm => ok m (by simp [hm]))]
      congr 1
      rw [show ((cycle n q).map v).sum = _ from eqc q (ok q (by simp))]
      dsimp only [term]
      split <;> simp
  have perm := (cycles_complete n allowed).map v
  have sums := perm.sum_eq
  simp only [List.map_append,List.sum_append] at sums
  rw [fold (negativeCycles n) (fun q h => List.mem_append_right _ h),
    fold (positiveCycles n) (fun q h => List.mem_append_left _ h)] at sums
  change ((units n).map v).sum = (((positiveCycles n).map term).sum -
    ((negativeCycles n).map term).sum : Int)
  rw [Int.cast_sub]
  linear_combination sums

/-- A positive weighted sum of squared-distance excesses rules out all the
embeddingwise diameter inequalities, since every weight is a squared norm. -/
theorem witness_of_positive {I : Type*} [Fintype I] (weight other diameter : I → ℂ)
    (positive : 0 < ∑ i, ‖weight i‖^2 * (‖other i‖^2 - ‖diameter i‖^2)) :
    ∃ i, ‖diameter i‖ < ‖other i‖ := by
  by_contra! cap
  apply (not_lt_of_ge (Finset.sum_nonpos (fun i _ => ?_))) positive
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
    (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) (cap i) _))

end Erdos132.WeightedTrace

#print axioms Erdos132.WeightedTrace.cycle_value
#print axioms Erdos132.WeightedTrace.root_sum
#print axioms Erdos132.WeightedTrace.witness_of_positive
